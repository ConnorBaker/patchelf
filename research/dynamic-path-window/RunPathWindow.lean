import PathWindowEdit
import Lean
open ElfDenotation Growth LocalRoles RoleCore

def main (args : List String) : IO Unit := do
  let [input,output,op,str,policy] := args | throw (IO.userError "input output remove|rpath|runpath text keep|move")
  let bs := str.toUTF8.data.toList
  if h : ∀ b ∈ bs, b ≠ 0 then
    let req : Option (RequestedEffects.PathMode × Text) ← match op with
      | "remove" => pure none
      | "rpath" => pure (some (.rpath,⟨bs,h⟩))
      | "runpath" => pure (some (.runpath,⟨bs,h⟩))
      | _ => throw (IO.userError "unknown request")
    unless policy == "keep" || policy == "move" do throw (IO.userError "unknown policy")
    let src := Buffer.ofByteArray (← IO.FS.readBinFile input)
    match PathWindowEdit.realize src req (policy == "move") with
    | .ok target => IO.FS.writeBinFile output target.val.toByteArray; IO.println "accepted"
    | .error e => IO.println e
  else throw (IO.userError "NUL")
