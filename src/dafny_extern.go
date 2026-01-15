package Program

import (
    "bufio"
    "fmt"
    "os"
    "os/exec"
    "sync"
    "strings"

    m_EnvoyToSmt "EnvoyToSmt"
    _dafny "dafny"
)

// Global map to hold state for each solver instance
var solverMap sync.Map // map[*RealSmtSolver]*Z3Wrapper

type Z3Wrapper struct {
    cmd    *exec.Cmd
    stdin  *bufio.Writer
    stdout *bufio.Scanner
}

func (_this *RealSmtSolver) Initialize() {
    cmd := exec.Command("z3", "-in")
    
    stdinPipe, err := cmd.StdinPipe()
    if err != nil {
        fmt.Printf("Error creating stdin pipe: %v\n", err)
        return
    }
    
    stdoutPipe, err := cmd.StdoutPipe()
    if err != nil {
        fmt.Printf("Error creating stdout pipe: %v\n", err)
        return
    }
    
    if err := cmd.Start(); err != nil {
        fmt.Printf("Error starting z3: %v\n", err)
        return
    }
    
    wrapper := &Z3Wrapper{
        cmd:    cmd,
        stdin:  bufio.NewWriter(stdinPipe),
        stdout: bufio.NewScanner(stdoutPipe),
    }
    
    solverMap.Store(_this, wrapper)
}

func (_this *RealSmtSolver) SendCommand(cmdSeq _dafny.Sequence) bool {
    wrapperInterface, ok := solverMap.Load(_this)
    if !ok {
        return false
    }
    wrapper := wrapperInterface.(*Z3Wrapper)
    
    cmdStr := cmdSeq.VerbatimString(false)
    _, err := wrapper.stdin.WriteString(cmdStr + "\n")
    if err != nil {
        return false
    }
    err = wrapper.stdin.Flush()
    return err == nil
}

func (_this *RealSmtSolver) CheckSat() m_EnvoyToSmt.SmtResult {
    wrapperInterface, ok := solverMap.Load(_this)
    if !ok {
        return m_EnvoyToSmt.Companion_SmtResult_.Create_Error_(_dafny.UnicodeSeqOfUtf8Bytes("Solver not initialized"))
    }
    wrapper := wrapperInterface.(*Z3Wrapper)
    
    _, err := wrapper.stdin.WriteString("(check-sat)\n")
    if err != nil {
        return m_EnvoyToSmt.Companion_SmtResult_.Create_Error_(_dafny.UnicodeSeqOfUtf8Bytes(err.Error()))
    }
    wrapper.stdin.Flush()
    
    if wrapper.stdout.Scan() {
        line := wrapper.stdout.Text()
        line = strings.TrimSpace(line)
        if line == "sat" {
            return m_EnvoyToSmt.Companion_SmtResult_.Create_Sat_()
        } else if line == "unsat" {
            return m_EnvoyToSmt.Companion_SmtResult_.Create_Unsat_()
        } else {
            return m_EnvoyToSmt.Companion_SmtResult_.Create_Unknown_()
        }
    }
    
    return m_EnvoyToSmt.Companion_SmtResult_.Create_Error_(_dafny.UnicodeSeqOfUtf8Bytes("No output from Z3"))
}

func (_this *RealSmtSolver) GetValue(variable _dafny.Sequence) _dafny.Sequence {
    wrapperInterface, ok := solverMap.Load(_this)
    if !ok {
        return _dafny.UnicodeSeqOfUtf8Bytes("Error: Solver not initialized")
    }
    wrapper := wrapperInterface.(*Z3Wrapper)
    
    varName := variable.VerbatimString(false)
    cmd := fmt.Sprintf("(get-value (%s))", varName)
    
    _, err := wrapper.stdin.WriteString(cmd + "\n")
    if err != nil {
        return _dafny.UnicodeSeqOfUtf8Bytes("Error: Failed to write to Z3")
    }
    wrapper.stdin.Flush()
    
    if wrapper.stdout.Scan() {
        line := wrapper.stdout.Text()
        parts := strings.Split(line, " ")
        if len(parts) >= 2 {
            last := parts[len(parts)-1]
            last = strings.TrimSuffix(last, "))")
            last = strings.TrimSuffix(last, ")")
            return _dafny.UnicodeSeqOfUtf8Bytes(last)
        }
    }
    
    return _dafny.UnicodeSeqOfUtf8Bytes("Error: Parse failed")
}

func (_this *RealSmtSolver) ReadFile(path _dafny.Sequence) (_dafny.Sequence, bool) {
    p := path.VerbatimString(false)
    data, err := os.ReadFile(p)
    if err != nil {
        return _dafny.EmptySeq, false
    }
    s := string(data)
    s = strings.ReplaceAll(s, "\r", "")
    return _dafny.UnicodeSeqOfUtf8Bytes(s), true
}
