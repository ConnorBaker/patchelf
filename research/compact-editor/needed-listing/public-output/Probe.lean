import Main

def probe (file : String) (limit : Option Nat) : IO (UInt32 × Array ByteArray × ByteArray) := do
  let calls ← IO.mkRef (#[] : Array ByteArray)
  let stderr ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let base := IO.FS.Stream.ofBuffer stderr
  let output := {base with write := fun bytes => do
    if limit == some (← calls.get).size then throw (IO.userError "stdout refused this line")
    calls.modify (·.push bytes)}
  let rc ← IO.withStderr base <| IO.withStdout output <| mainBytes ["--print-needed".toUTF8,file.toUTF8]
  return (rc,← calls.get,(← stderr.get).data)

def runProbe : IO Unit := do
  let some path ← IO.getEnv "ELF_WORLDS" | throw (IO.userError "missing package fixtures")
  let invalid := "patchelf: string table index out of bounds\n"
  let refused := "patchelf: stdout refused this line\n"
  for (file,limit,lines,msg) in [
      ("all",none,#["\n","libfirst.so\n","libkeep.so\n"],""),
      ("late",none,#["\n","libfirst.so\n"],invalid),
      ("all",some 0,#[],refused),
      ("late",some 1,#["\n"],refused),
      ("late",some 2,#["\n","libfirst.so\n"],invalid)] do
    let got ← probe (path ++ "/" ++ file) limit
    unless got == (if msg.isEmpty then 0 else 1,lines.map String.toUTF8,msg.toUTF8) do
      throw (IO.userError s!"unexpected command effect for {file} at {limit}")
    IO.println s!"{file}, stdout limit {limit}, status {got.1}, {lines.size} lines"

#eval runProbe
