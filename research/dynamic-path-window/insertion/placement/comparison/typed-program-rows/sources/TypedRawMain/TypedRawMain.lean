import TypedGapInsertion
open ElfDenotation Growth LocalRoles RoleCore

def main (args : List String) : IO Unit := do
  let [input,output,action,value] := args | throw (IO.userError "INPUT OUTPUT runpath|rpath TEXT")
  let bytes := value.toUTF8.data.toList
  if noNul : ∀ b ∈ bytes, b ≠ 0 then
    let path : Text := ⟨bytes,noNul⟩
    let src := Buffer.ofByteArray (← IO.FS.readBinFile input)
    let result := do
      let before ← DirectBoundary.readBoundary src
      let mode ← match action with
        | "runpath" => pure RequestedEffects.PathMode.runpath
        | "rpath" => pure RequestedEffects.PathMode.rpath
        | _ => throw "raw action"
      TypedGapInsertion.constructWithReuse true src before mode path
    match result with
    | .ok dst => IO.FS.writeBinFile output dst.toByteArray
    | .error e => throw (IO.userError e)
  else throw (IO.userError "path contains NUL")
