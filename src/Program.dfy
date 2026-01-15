include "EnvoyToSmt.dfy"
include "Analysis.dfy"

module Program {
  import opened EnvoyToSmt
  import opened Analysis

  class {:extern} RealSmtSolver extends SmtSolver {
      constructor() {}
      method {:extern} Initialize()
      method {:extern} SendCommand(cmd: string) returns (success: bool) 
      method {:extern} CheckSat() returns (result: SmtResult) 
      method {:extern} GetValue(variable: string) returns (val: string) 
      method {:extern} ReadFile(path: string) returns (content: string, ok: bool)
          ensures ok ==> forall k :: 0 <= k < |content| ==> content[k] != '\r'
  }

  method Main(args: seq<string>) {
      if |args| <= 1 {
          print "Usage:\n";
          print "  envoy-verifier analyze <config_file>\n";
          print "  envoy-verifier check-eq <config1> <config2>\n";
          print "  envoy-verifier query <config_file> <path>\n";
          print "  envoy-verifier verify-redundancy <config_file>\n";
          return;
      }
      
      var command := args[1];
      
      if command == "check-eq" && |args| >= 4 {
          var path1 := args[2];
          var path2 := args[3];
          
          var solver := new RealSmtSolver();
          solver.Initialize();
          
          var c1raw, ok1 := solver.ReadFile(path1);
          var c2raw, ok2 := solver.ReadFile(path2);
          
          if !ok1 || !ok2 {
             print "Error reading files.\n";
             return;
          }
          
          var config1: Config;
          if |c1raw| > 0 {
             config1 := ParseEnvoyConfig(c1raw);
          } else {
             config1 := Config([]);
          }

          var config2: Config;
          if |c2raw| > 0 {
             config2 := ParseEnvoyConfig(c2raw);
          } else {
             config2 := Config([]);
          }
          
          if |c1raw| == 0 || |c2raw| == 0 {
             print "Warning: One of the config files is empty.\n";
          }
          
          var equiv := CheckEquivalence(config1, config2, solver);
          if equiv {
              print "RESULT: EQUIVALENT\n";
          } else {
              print "RESULT: NOT EQUIVALENT\n";
          }
          
      } else if command == "query" && |args| >= 4 {
          var path := args[2];
          var packetPath := args[3];
          
          var solver := new RealSmtSolver();
          solver.Initialize();
          
          var content, ok := solver.ReadFile(path);
          if !ok {
             print "Error reading file.\n";
             return;
          }

          if |content| == 0 {
             print "Error: Empty file\n";
             return;
          }
          
          var config := ParseEnvoyConfig(content);
          var action := QueryPacket(config, packetPath, solver);
          print "Action: ", action, "\n";
          
      } else if command == "verify-redundancy" && |args| >= 3 {
          var path := args[2];
           var solver := new RealSmtSolver();
          solver.Initialize();
          
          var content, ok := solver.ReadFile(path);
          if !ok {
             print "Error reading file.\n";
             return;
          }

          if |content| == 0 {
             print "Error: Empty file\n";
             return;
          }
          
          var config := ParseEnvoyConfig(content);
          FindRedundantRoutes(config, solver);
          
      } else {
          // Default: analyze
          // Usage: envoy-verifier [analyze] <config_file>
          var path := "";
          if args[1] == "analyze" {
              if |args| < 3 {
                  print "Usage: envoy-verifier analyze <config_file>\n";
                  return;
              }
              path := args[2];
          } else {
              path := args[1];
          }

          var solver := new RealSmtSolver();
          var content, ok := solver.ReadFile(path);
          
          if !ok {
              print "Error reading file\n";
              return;
          }
          
          if |content| == 0 {
              print "Error: Empty file\n";
              return;
          }
          
          var config := ParseEnvoyConfig(content);
          var smt := ConvertToSmt(config);
          print smt;
      }
  }
}
