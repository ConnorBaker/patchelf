import TrailingReactivation
open ElfDenotation Growth LocalRoles RoleCore

def main (args : List String) : IO Unit := do
  let [input,output,which,value] := args | throw (IO.userError "INPUT OUTPUT rpath|runpath TEXT")
  let mode : RequestedEffects.PathMode ← match which with
    | "rpath" => pure .rpath | "runpath" => pure .runpath | _ => throw (IO.userError "unknown mode")
  let bytes := value.toUTF8.data.toList
  if clean : ∀ b ∈ bytes, b ≠ 0 then
    let source := Buffer.ofByteArray (← IO.FS.readBinFile input)
    let target ← IO.ofExcept (TrailingReactivation.activate source mode ⟨bytes,clean⟩)
    IO.FS.writeBinFile output target.toByteArray
  else throw (IO.userError "embedded NUL")
