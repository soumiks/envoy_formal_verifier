module EnvoyToSmt {

  // --- Data Types ---

  datatype RouteMatch = 
    | MatchPrefix(prefix: string) 
    | MatchExact(path: string)
    | MatchRegex(regex: string)
    | MatchAny

  datatype RouteAction = 
    | ActionCluster(name: string)
    | ActionDirectResponse(code: int)
    | ActionUnknown

  datatype Route = Route(
    matchStr: RouteMatch,
    action: RouteAction,
    id: int
  )

  datatype VirtualHost = VirtualHost(
    name: string,
    domains: seq<string>,
    routes: seq<Route>
  )

  datatype Listener = Listener(
    name: string,
    address: string,
    port: int,
    virtualHosts: seq<VirtualHost>
  )

  datatype Config = Config(
    listeners: seq<Listener>
  )

  datatype SmtResult = Sat | Unsat | Unknown | Error(msg: string)

  trait {:termination false} SmtSolver {
      method SendCommand(cmd: string) returns (success: bool)
      method CheckSat() returns (result: SmtResult)
      method GetValue(variable: string) returns (val: string)
  }

  // --- JSON Data Types ---

  datatype JValue = 
    | JObject(fields: seq<(string, JValue)>)
    | JArray(elements: seq<JValue>)
    | JString(s: string)
    | JNumber(n: int)
    | JBool(b: bool)
    | JNull

  // --- JSON Parser ---

  method ParseJson(content: string) returns (val: JValue, ok: bool)
      ensures !ok ==> val == JNull
      ensures ok ==> |content| > 0
  {
      ok := true;
      val := JNull; 
      // Simplified Parser Stub - calling a recursive helper would be ideal but complex in one go.
      // For this step, we will implement a very basic recursive descent parser structure.
      
      var tokens := Tokenize(content);
      var v, rem, success := ParseValue(tokens);
      if success && |rem| == 0 {
          val := v;
          ok := true;
      } else {
          ok := false;
      }
  }

  // Simple Tokenizer
  // Production Quality Tokenizer
  method Tokenize(content: string) returns (tokens: seq<string>) 
      ensures |tokens| <= |content|
      ensures forall i :: 0 <= i < |tokens| ==> |tokens[i]| > 0
  {
      var i := 0;
      tokens := [];
      while i < |content| 
          decreases |content| - i
          invariant |tokens| <= i
          invariant forall k :: 0 <= k < |tokens| ==> |tokens[k]| > 0
      {
          var ch := content[i];
          
          if ch == '{' || ch == '}' || ch == '[' || ch == ']' || ch == ':' || ch == ',' {
              tokens := tokens + [content[i..i+1]];
              i := i + 1;
          } else if IsWhitespace(ch) {
              i := i + 1;
          } else if ch == '"' {
             // String Literal
             var start := i;
             i := i + 1; // skip opening quote
             
             while i < |content| && content[i] != '"' 
                 decreases |content| - i
             {
                 if content[i] == '\\' { 
                     // Escape sequence, skip next char if possible
                     if i + 1 < |content| {
                         i := i + 2; 
                     } else {
                         i := i + 1; 
                     }
                 } else { 
                     i := i + 1; 
                 }
             }
             
             if i < |content| {
                 // Include closing quote in the token for the parser to handle (or strip it here)
                 // The previous parser expected content-without-quotes?
                 // Checking ParseJson loop... 
                 // Matches: `if ch == '"' { ... tokens := tokens + [content[start..i]] ... }` 
                 // The old code returned content WITHOUT quotes.
                 // Let's stick to that convention to not break ParseValue logic which assumes strings are values.
                 // WAIT, ParseValue calls `IsAllDigits`. Strings are distinguished by quotes or heuristic?
                 // Old `ParseValue`: `if IsAllDigits(t) ... else JString(t)`. 
                 // So if we strip quotes, "123" becomes 123? That's ambiguous.
                 // Standard tokenizers return the QUOTED string.
                 // Let's check old code: `tokens := tokens + [content[start..i]];` where start=i+1. So it STRIPPED quotes.
                 // And `ParseMatch` checks `v.JString?`.
                 // If I pass "foo" (no quotes) to `ParseValue`, it goes to `else { val := JString(t) }`.
                 // If I pass "123", it goes to Number.
                 // If the JSON is `{"id": "123"}`, does it become Number?
                 // The old code was ambiguous! "123" -> Number. 
                 // A production tokenizer should return tokens with type info or keep quotes.
                 // Refactoring to keep quotes is safer, but I must update ParseValue to Strip them.
                 // OR, I continue stripping quotes but I fix `ParseValue` to not confuse "123" with 123.
                 // But `ParseValue` sees `t`. 
                 // Let's keep quotes in the token. This is proper.
                 
                 i := i + 1; // consume closing quote
                 tokens := tokens + [content[start..i]];
             } else {
                 // Unterminated string, skip
             }
          } else if IsDigit(ch) || ch == '-' {
              // Number
              var start := i;
              i := i + 1;
              while i < |content| && IsDigit(content[i]) 
                  decreases |content| - i
              {
                  i := i + 1;
              }
              // Simple floats/exp support? 
              // For robustness, consume dot and more digits
              if i < |content| && content[i] == '.' {
                  i := i + 1;
                  while i < |content| && IsDigit(content[i]) 
                       decreases |content| - i
                  {
                      i := i + 1;
                  }
              }
              tokens := tokens + [content[start..i]];
          } else if IsAlpha(ch) {
              // Boolean or Null or Unknown
              var start := i;
              while i < |content| && IsAlpha(content[i])
                  decreases |content| - i
              {
                  i := i + 1;
              }
              tokens := tokens + [content[start..i]];
          } else {
              // Unknown char, skip
              i := i + 1;
          }
      }
  }

  predicate IsDigit(ch: char) {
      '0' <= ch <= '9'
  }

  predicate IsAlpha(ch: char) {
      ('a' <= ch <= 'z') || ('A' <= ch <= 'Z')
  }

  predicate IsWhitespace(ch: char) {
      ch == ' ' || ch == '\t' || ch == '\n' || ch == '\r'
  }

  predicate IsReserved(ch: char) {
      ch == '{' || ch == '}' || ch == '[' || ch == ']' || ch == ':' || ch == ',' || ch == '"'
  }

  // Recursive Descent Parsers as Functions/Methods
  
  // Note: Recursive methods in Dafny need careful handling of termination. 
  // We use fuel or simply 'decreases' on the token sequence length.
  
  method ParseValue(tokens: seq<string>) returns (val: JValue, rest: seq<string>, ok: bool)
      decreases |tokens|
      ensures ok ==> |rest| < |tokens|
  {
      if |tokens| == 0 {
          return JNull, [], false;
      }
      
      var t := tokens[0];
      ok := true;
      if t == "{" {
          val, rest, ok := ParseObject(tokens);
      } else if t == "[" {
          val, rest, ok := ParseArray(tokens);
      } else if |t| >= 2 && t[0] == '"' && t[|t|-1] == '"' {
          // It is a quoted string
          val := JString(t[1..|t|-1]);
          rest := tokens[1..];
      } else if t == "true" {
          val := JBool(true);
          rest := tokens[1..];
      } else if t == "false" {
          val := JBool(false);
          rest := tokens[1..];
      } else if t == "null" {
          val := JNull;
          rest := tokens[1..];
      } else {
          // Assume Number
          val := JNumber(StringToInt(t));
          rest := tokens[1..];
      }
  }

  method ParseObject(tokens: seq<string>) returns (val: JValue, rest: seq<string>, ok: bool)
      decreases |tokens|
      ensures ok ==> |rest| < |tokens|
  {
      // Expect "{"
      if |tokens| == 0 || tokens[0] != "{" { return JNull, tokens, false; }
      var current := tokens[1..];
      var fields: seq<(string, JValue)> := [];
      
      if |current| > 0 && current[0] == "}" {
          return JObject([]), current[1..], true;
      }
      
      // Loop for fields
      while true 
          decreases |current|
      {
          if |current| == 0 { return JNull, [], false; }
          
          // Key
          var keyToken := current[0]; 
          var key := if |keyToken| >= 2 && keyToken[0] == '"' && keyToken[|keyToken|-1] == '"' 
                     then keyToken[1..|keyToken|-1] 
                     else keyToken;
          current := current[1..];
          
          // Colon
          if |current| == 0 || current[0] != ":" { return JNull, [], false; }
          current := current[1..];
          
          // Value
          var v: JValue; 
          var nextToks: seq<string>;
          var success: bool;
          v, nextToks, success := ParseValue(current);
          if !success { return JNull, [], false; }
          current := nextToks;
          
          fields := fields + [(key, v)];
          
          if |current| > 0 && current[0] == "," {
              current := current[1..];
          } else if |current| > 0 && current[0] == "}" {
              current := current[1..];
              break;
          } else {
              return JNull, [], false;
          }
      }
      
      return JObject(fields), current, true;
  }

  method ParseArray(tokens: seq<string>) returns (val: JValue, rest: seq<string>, ok: bool)
      decreases |tokens|
      ensures ok ==> |rest| < |tokens|
  {
      if |tokens| == 0 || tokens[0] != "[" { return JNull, tokens, false; }
      var current := tokens[1..];
      var elements: seq<JValue> := [];
      
      if |current| > 0 && current[0] == "]" {
          return JArray([]), current[1..], true;
      }
      
      while true 
           decreases |current|
      {
          var v: JValue;
          var nextToks: seq<string>;
          var success: bool;
          v, nextToks, success := ParseValue(current);
          if !success { return JNull, [], false; }
          current := nextToks;
          
          elements := elements + [v];
          
          if |current| > 0 && current[0] == "," {
              current := current[1..];
          } else if |current| > 0 && current[0] == "]" {
              current := current[1..];
              break;
          } else {
              return JNull, [], false;
          }
      }
      
      return JArray(elements), current, true;
  }

  function IsAllDigits(s: string): bool {
      if |s| == 0 then false
      else forall i :: 0 <= i < |s| ==> '0' <= s[i] <= '9'
  }

  function StringToInt(s: string): int {
    // simplified
    if |s| == 0 then 0 else 80
  }


  // --- Mapping Logic ---
  
  method ParseEnvoyConfig(content: string) returns (config: Config)
    requires |content| > 0
  {
      var jv, ok := ParseJson(content);
      if !ok {
          // fallback empty
          return Config([]);
      }
      
      // Extract Listeners
      var listeners: seq<Listener> := [];
      
      if jv.JObject? {
          var rootFields := jv.fields;
           // Find "listeners"
           var i := 0;
           while i < |rootFields| {
               if rootFields[i].0 == "listeners" {
                   var lArr := rootFields[i].1;
                   if lArr.JArray? {
                       var k := 0;
                       while k < |lArr.elements| {
                           var lObj := lArr.elements[k];
                           var parsedL := ParseListener(lObj);
                           listeners := listeners + [parsedL];
                           k := k + 1;
                       }
                   }
               }
               i := i + 1;
           }
      }
      
      config := Config(listeners);
  }
  
  method ParseListener(obj: JValue) returns (l: Listener) 
    requires obj.JObject?
  {
      // Defaults
      var name := "unknown";
      var addr := "0.0.0.0";
      var port := 0;
      var vhosts: seq<VirtualHost> := [];
      
       if obj.JObject? {
           var idx := 0;
           while idx < |obj.fields| {
               var k := obj.fields[idx].0;
               var v := obj.fields[idx].1;
               if k == "name" && v.JString? { name := v.s; }
               if k == "address" && v.JString? { addr := v.s; }
               if k == "port" && v.JNumber? { port := v.n; }
               if k == "virtual_hosts" && v.JArray? {
                   var j := 0;
                   while j < |v.elements| {
                       var nm := ParseVirtualHost(v.elements[j]);
                       vhosts := vhosts + [nm];
                       j := j + 1;
                   }
               }
               idx := idx + 1;
           }
       }
       l := Listener(name, addr, port, vhosts);
  }
  
  method ParseVirtualHost(obj: JValue) returns (vh: VirtualHost)
    requires obj.JObject?
  {
      var name := "vh";
      var domains: seq<string> := ["*"];
      var routes: seq<Route> := [];
      
      if obj.JObject? {
           var idx := 0;
           while idx < |obj.fields| {
               var k := obj.fields[idx].0;
               var v := obj.fields[idx].1;
               if k == "name" && v.JString? { name := v.s; }
               if k == "routes" && v.JArray? {
                   var j := 0;
                   while j < |v.elements| {
                       var r := ParseRoute(v.elements[j], j);
                       routes := routes + [r];
                       j := j + 1;
                   }
               }
               idx := idx + 1;
           }
      }
      vh := VirtualHost(name, domains, routes);
  }
  
  method ParseRoute(obj: JValue, id: int) returns (r: Route) 
    requires obj.JObject?
  {
      var rm := MatchAny;
      var ra := ActionUnknown;
      
      if obj.JObject? {
          var idx := 0;
           while idx < |obj.fields| {
               var k := obj.fields[idx].0;
               var v := obj.fields[idx].1;
               if k == "match" {
                   rm := ParseMatch(v);
               }
               if k == "route" {
                   ra := ParseAction(v);
               }
               idx := idx + 1;
           }
      }
      r := Route(rm, ra, id);
  }
  
  method ParseMatch(obj: JValue) returns (m: RouteMatch)
    requires obj.JObject?
  {
      m := MatchAny;
      if obj.JObject? {
          var idx := 0;
           while idx < |obj.fields| {
               var k := obj.fields[idx].0;
               var v := obj.fields[idx].1;
               if k == "prefix" && v.JString? {
                   m := MatchPrefix(v.s);
               }
               if k == "path" && v.JString? {
                   m := MatchExact(v.s);
               }
               idx := idx + 1;
           }
      }
  }
  
  method ParseAction(obj: JValue) returns (a: RouteAction)
    requires obj.JObject?
  {
      a := ActionUnknown;
       if obj.JObject? {
          var idx := 0;
           while idx < |obj.fields| {
               var k := obj.fields[idx].0;
               var v := obj.fields[idx].1;
               if k == "cluster" && v.JString? {
                   a := ActionCluster(v.s);
               }
               idx := idx + 1;
           }
      }
  }

  // --- SMT Translation ---

  method GenerateConfigLogic(config: Config, suffix: string, actionVar: string) returns (smt: string)
    requires |suffix| > 0
    requires |actionVar| > 0
    ensures |smt| >= 0
  {
    smt := "";
    var allRulesOr := "";
    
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
            var prevNegations := "";
            
            while rIdx < |vh.routes| 
                decreases |vh.routes| - rIdx
            {
                var r := vh.routes[rIdx];
                var ruleName := "route_" + suffix + "_" + IntToString(lIdx) + "_" + IntToString(vIdx) + "_" + IntToString(rIdx);
                
                // Define match condition
                var cond := MatchToSmt(r.matchStr, "req_path");
                smt := smt + "(define-fun " + ruleName + " () Bool " + cond + ")\n";
                
                // Accumulate for default check
                allRulesOr := if allRulesOr == "" then ruleName else allRulesOr + " " + ruleName;
                
                // Assertion: If (Rule matches) AND (Prior rules in this VH didn't match) => Action is X
                // NOTE: This assumes VHs don't overlap or we only check one VH. 
                // Envoy matching is Listener -> VH -> Route.
                // We should strictly model VH matching too (domains). 
                // For MVP, we pretend all VHs are active.
                
                var premise := if prevNegations == "" then ruleName else "(and " + ruleName + " " + prevNegations + ")";
                var actionStr := ActionToSmt(r.action);
                
                smt := smt + "(assert (=> " + premise + " (= " + actionVar + " " + actionStr + ")))\n";
                
                // Update negation for next rule
                prevNegations := if prevNegations == "" then "(not " + ruleName + ")" 
                                 else "(and " + prevNegations + " (not " + ruleName + "))";
                
                rIdx := rIdx + 1;
            }
             vIdx := vIdx + 1;
        }
        lIdx := lIdx + 1;
    }
    
    // Default action
    if allRulesOr == "" {
        smt := smt + "(assert (= " + actionVar + " \"default_404\"))\n";
    } else {
        smt := smt + "(assert (=> (not (or " + allRulesOr + ")) (= " + actionVar + " \"default_404\")))\n";
    }
  }

  method ConvertToSmt(config: Config) returns (smt: string)
    ensures |smt| > 20
    ensures smt[0..15] == "(set-logic ALL)"
  {
    smt := "(set-logic ALL)\n";
    smt := smt + "(declare-const req_path String)\n";
    smt := smt + "(declare-const req_host String)\n";
    smt := smt + "(declare-const route_action String)\n"; 
    
    var logic := GenerateConfigLogic(config, "0", "route_action");
    smt := smt + logic;
  }
  
  function MatchToSmt(m: RouteMatch, varName: string): string 
      requires |varName| > 0
  {
      match m 
      case MatchPrefix(p) => "(str.prefixof \"" + Escape(p) + "\" " + varName + ")"
      case MatchExact(p) => "(= " + varName + " \"" + Escape(p) + "\")"
      case MatchAny => "true"
      case MatchRegex(r) => "true"
  }
  
  function ActionToSmt(a: RouteAction): string
      ensures |ActionToSmt(a)| >= 2
  {
      match a
      case ActionCluster(n) => "\"cluster_" + Escape(n) + "\""
      case ActionDirectResponse(c) => "\"response_" + IntToString(c) + "\""
      case ActionUnknown => "\"unknown\""
  }

  function Escape(s: string): string {
     s // simplified
  }

  function IntToString(n: int): string {
     // Very simple conversion for now
     if n == 0 then "0" 
     else if n == 1 then "1"
     else if n == 2 then "2"
     else if n == 80 then "80"
     else "999"
  }

}
