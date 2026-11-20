import SymbolChoiceStages
open ElfDenotation Growth LocalRoles RoleCore

private def refs (values : List (Nat × Text)) := values.map fun (tag,text) => (tag,text.val.map UInt8.toNat)
private def nameBytes : Name → Bool × List Nat
  | .noName => (false,[])
  | .named t => (true,t.val.map UInt8.toNat)

def main (args : List String) : IO Unit := do
  match args with
  | ["read",file] =>
    let ((paths,retained),names) ← IO.ofExcept (SymbolRunpathChoice.observe (Buffer.ofByteArray (← IO.FS.readBinFile file)))
    IO.println (repr (refs paths,refs retained,names.map nameBytes))
  | [op,file,out,value] =>
    let src := Buffer.ofByteArray (← IO.FS.readBinFile file)
    let chars := value.toUTF8.data.toList
    if good : ∀ b ∈ chars, b ≠ 0 then
      let t : Text := ⟨chars,good⟩
      let result ← IO.ofExcept <| match op with
        | "set" => SymbolRunpathChoice.set src t
        | "stored" => do SymbolRunpathChoice.stored (← SymbolRunpathChoice.capture src) t
        | "fresh" => do SymbolRunpathChoice.fresh (← SymbolRunpathChoice.capture src) t
        | _ => .error "unknown policy"
      IO.FS.writeBinFile out result.target.toByteArray
      IO.println (repr result.policy)
    else throw (IO.userError "embedded NUL")
  | _ => throw (IO.userError "read FILE | set|stored|fresh FILE OUTPUT TEXT")
