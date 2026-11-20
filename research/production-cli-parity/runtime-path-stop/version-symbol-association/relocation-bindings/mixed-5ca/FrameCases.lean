import MixedImports
open Patchelf.Elf Patchelf.Elf.ClassView StoredNeeded PathVersionNeeds
def main (args : List String) : IO Unit := do
  let [file,offset'] := args | throw <| IO.userError "file original-header-file-offset"
  let src ← IO.FS.readBinFile file
  let some offset := offset'.toNat? | throw <| IO.userError "offset"
  let some s ← IO.ofExcept (pathNameSource src) | throw <| IO.userError "unsupported source"
  let some r := s.worlds.head?.bind (·.2.head?) | throw <| IO.userError "missing role"
  for (label,at',flip) in [("equal-index",offset+4,false), ("changed-index",offset+4,true),
                           ("changed-hash",offset+8,true), ("changed-aux",offset+20,true)] do
    let old := src[at']!
    let ws : Words := [(⟨at',1⟩,⟨#[if flip then old ^^^ 1 else old]⟩)]
    let before ← IO.ofExcept (localIndices src s.view r)
    let after ← IO.ofExcept (localIndices (emit src ws) s.view r)
    let qualified := (VersionSupport.qualifyDefinitions src ws s.view r).isOk
    IO.println (repr (label,qualified,before == after))
