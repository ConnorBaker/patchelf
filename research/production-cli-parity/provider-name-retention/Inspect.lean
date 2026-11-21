import Patchelf.Elf.MixedPathSpelling
open Patchelf.Elf ClassView StoredNeeded MappedRequirements NeededReplacement
def display (b : ByteArray) (tags : Nat → Bool) : Except String (List (Array (Nat × String))) := do
  let rows ← (← view b).stringRoles b tags
  return rows.map (fun (r : StringRefs) => r.map (fun (row : Nat × ByteArray) => (row.1,String.fromUTF8! row.2)))
def main (args : List String) : IO Unit := do
  let [srcfile,dstfile,old,new] := args | throw (IO.userError "missing args")
  let src ← IO.FS.readBinFile srcfile
  let out ← IO.FS.readBinFile dstfile
  IO.println (repr (display src pathStringTag,display out pathStringTag))
  let pairs := [(old.toUTF8,new.toUTF8)]
  IO.println (repr (checkPathStringRoles src out (some (29,"$ORIGIN/a".toUTF8)) pairs pathStringTag,
    checkPathStringRoles src out (some (29,"$ORIGIN/a".toUTF8)) pairs stringRefTag,
    checkElected (← IO.ofExcept (elect src)) out pairs))
