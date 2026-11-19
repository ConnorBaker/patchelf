import RuntimeOldAgreement
open ElfDenotation Growth RuntimeTrailingRemoval

def trial (source : Buffer) (run : Buffer → Except String Buffer) : IO (Buffer × Nat) := do
  let start ← IO.monoNanosNow
  let target ← IO.ofExcept (run source)
  let _ ← IO.ofExcept (runtime target)
  let bytes := target.toByteArray
  let count := bytes.size
  let stop ← IO.monoNanosNow
  unless count == source.size do throw (IO.userError "size")
  return (target,stop-start)

def main (args : List String) : IO Unit := do
  let [input,output] := args | throw (IO.userError "INPUT OUTPUT")
  let source := Buffer.ofByteArray (← IO.FS.readBinFile input)
  let (target,lowTime) ← trial source remove
  let old := StrippedRemoval.remove source
  match old with
  | .error msg => IO.println s!"low_ns={lowTime};old_rejects={msg}"
  | .ok _ =>
    let (high,highTime) ← trial source StrippedRemoval.remove
    unless target.toByteArray == high.toByteArray do throw (IO.userError "old bytes differ")
    IO.println s!"low_ns={lowTime};high_ns={highTime};equal_old_bytes=true"
  IO.FS.writeBinFile output target.toByteArray
