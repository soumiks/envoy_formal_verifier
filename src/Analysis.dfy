include "EnvoyToSmt.dfy"

module Analysis {
  import opened EnvoyToSmt

  method CheckEquivalence(c1: Config, c2: Config, solver: SmtSolver) returns (equiv: bool)
    requires |c1.listeners| > 0 || |c1.listeners| == 0
    modifies solver
  {
      // 1. Reset Solver
      var cmdOk := solver.SendCommand("(reset)");
      if !cmdOk {
          print "Error: Failed to reset solver\n";
          return false;
      }
      
      var _ := solver.SendCommand("(set-logic ALL)");

      // 2. Declare Shared Variables
      var _ := solver.SendCommand("(declare-const req_path String)"); 
      var _ := solver.SendCommand("(declare-const req_host String)");
      
      // 3. Declare Action Variables for both configs
      var _ := solver.SendCommand("(declare-const action_1 String)");
      var _ := solver.SendCommand("(declare-const action_2 String)");

      // 4. Generate Logic for Config 1
      // We pass suffix "1" and variable "action_1"
      var logic1 := GenerateConfigLogic(c1, "1", "action_1");
      var _ := solver.SendCommand(logic1);
      
      // 5. Generate Logic for Config 2
      // We pass suffix "2" and variable "action_2"
      var logic2 := GenerateConfigLogic(c2, "2", "action_2");
      var _ := solver.SendCommand(logic2);

      // 6. Assert Inequality
      // We want to find a case where action_1 != action_2
      var _ := solver.SendCommand("(assert (distinct action_1 action_2))");
      
      // 7. Check Sat
      var result := solver.CheckSat();
      match result {
          case Unsat => 
            // no counterexample => equivalent
            equiv := true;
          case Sat => 
            // counterexample found => not equivalent
            equiv := false;
            // Print counterexample details
            var path := solver.GetValue("req_path");
            var act1 := solver.GetValue("action_1");
            var act2 := solver.GetValue("action_2");
            print "Counterexample found!\n";
            print "  Path: ", path, "\n";
            print "  Action 1: ", act1, "\n";
            print "  Action 2: ", act2, "\n";
          case Unknown => 
            print "Solver returned unknown.\n";
            equiv := false;
          case Error(msg) => 
            print "Solver error: ", msg, "\n";
            equiv := false;
      }
  }

  method QueryPacket(config: Config, path: string, solver: SmtSolver) returns (action: string)
    requires |config.listeners| > 0 || |config.listeners| == 0
    modifies solver
  {
      var _ := solver.SendCommand("(reset)");
      var _ := solver.SendCommand("(set-logic ALL)");
      var _ := solver.SendCommand("(declare-const req_path String)"); 
      var _ := solver.SendCommand("(declare-const req_host String)");
      var _ := solver.SendCommand("(declare-const route_action String)");

      // 1. Generate Config Logic
      var logic := GenerateConfigLogic(config, "0", "route_action");
      var _ := solver.SendCommand(logic);

      // 2. Assert Packet constraints
      // "path" is what we are querying for.
      // We assert that req_path == "path"
      var _ := solver.SendCommand("(assert (= req_path \"" + Escape(path) + "\"))");

      // 3. Check Sat
      var result := solver.CheckSat();
      match result {
          case Sat => 
              // If Sat, get the value of action
              action := solver.GetValue("route_action");
          case Unsat => 
              action := "UNSAT (Impossible path?)";
          case Unknown => 
              action := "UNKNOWN";
          case Error(msg) => 
              action := "ERROR: " + msg;
      }
  }

  method FindRedundantRoutes(config: Config, solver: SmtSolver)
    requires |config.listeners| > 0 || |config.listeners| == 0
    modifies solver
  {
      var _ := solver.SendCommand("(reset)");
      var _ := solver.SendCommand("(set-logic ALL)");
      var _ := solver.SendCommand("(declare-const req_path String)"); 
      var _ := solver.SendCommand("(declare-const req_host String)");

      print "Checking redundancy...\n";

      var lIdx := 0;
      while lIdx < |config.listeners| 
          decreases |config.listeners| - lIdx
      {
          var l := config.listeners[lIdx];
          var vIdx := 0;
          while vIdx < |l.virtualHosts| 
              decreases |l.virtualHosts| - vIdx
          {
              var vh := l.virtualHosts[vIdx];
              var rIdx := 0;
              var prevNegations := ""; // Accumulate (not r0) (not r1)...
              
              while rIdx < |vh.routes| 
                  decreases |vh.routes| - rIdx
              {
                  var r := vh.routes[rIdx];
                  var ruleName := "route_" + IntToString(lIdx) + "_" + IntToString(vIdx) + "_" + IntToString(rIdx);
                  
                  // 1. Define the match condition for THIS rule
                  var cond := MatchToSmt(r.matchStr, "req_path");
                  var _ := solver.SendCommand("(define-fun " + ruleName + " () Bool " + cond + ")");
                  
                  // 2. Check if (ThisRule AND PrevNegations) is Satisfiable
                  var _ := solver.SendCommand("(push 1)"); // Save state
                  
                  var checkExpr := if prevNegations == "" then ruleName 
                                   else "(and " + ruleName + " " + prevNegations + ")";
                                   
                  var _ := solver.SendCommand("(assert " + checkExpr + ")");
                  var res := solver.CheckSat();
                  
                  if res.Unsat? {
                      print "Redundant Route Found: Listener ", l.name, ", VH ", vh.name, ", Route #", rIdx, " (Config ID: ", r.id, ")\n";
                  }
                  
                  var _ := solver.SendCommand("(pop 1)"); // Restore state
                  
                  // 3. Update prevNegations for the NEXT rule
                  // We perform this update regardless of whether the current rule is redundant or not,
                  // because physically it exists in the chain and takes precedence (even if it matches empty set, though then negation is true)
                  // Wait, if a rule is redunduant because it's shadowed, it definitely eats matching packets?
                  // No, if it's Unsat because match is impossible (e.g. "path=foo" AND "path=bar"), then it eats nothing.
                  // BUT usually redundancy is "Shadowing": i.e. Previous rules cover 100% of this rule's space.
                  // So `(ThisRule AND PrevRule)` is Unsat.
                  // The rule itself consumes packets that match it.
                  // So we MUST add `(not ruleName)` to prevNegations.
                  
                  prevNegations := if prevNegations == "" then "(not " + ruleName + ")" 
                                   else "(and " + prevNegations + " (not " + ruleName + "))";

                  rIdx := rIdx + 1;
              }
              vIdx := vIdx + 1;
          }
          lIdx := lIdx + 1;
      }
      print "Redundancy check complete.\n";
  }
}
