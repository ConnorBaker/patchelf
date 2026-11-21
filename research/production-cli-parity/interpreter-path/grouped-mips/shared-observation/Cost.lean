import Patchelf.Elf.ClassCacheNotes
def main (args : List String) : IO Unit := do
  let [mode, src, request] := args | throw (IO.userError "expected mode and two files")
  let file ← IO.FS.readBinFile src
  let operand ← IO.FS.readBinFile request
  let len := file.size - 1024
  let t ← IO.monoMsNow
  let mut yes := 0
  for pos in [:512] do
    let result := if mode == "old" then decide (operand.size ≤ len) && file.extract pos (pos+operand.size) == operand
      else if mode == "clip" then file.extract pos (min (pos+operand.size) (pos+len)) == operand
      else file.toByteSlice pos (min (pos+operand.size) (pos+len)) == operand.toByteSlice
    if result then yes := yes+1
  IO.println s!"{mode} {yes} {(← IO.monoMsNow) - t}"
