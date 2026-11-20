import Patchelf.Elf.MappedPathSet
open Patchelf.Elf ClassView
def observe (file : ByteArray) := do
 let some s ← pathNameSource file | throw "unsupported"
 PathVersionNeeds.atSource file s
def main (args : List String) : IO Unit := do
 for file in args do
  let src ← IO.FS.readBinFile file
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "no source")
  let (_,ss) ← IO.ofExcept (MappedPathSet.versionResources src s)
  let old ← IO.ofExcept (observe src)
  for i in [:7] do
   let off := 2664+i
   for same in [true,false] do
    let byte := if same then src[off]! else 120
    let words : StoredNeeded.Words := [(⟨off,1⟩,ByteArray.empty.push byte)]
    let fresh := observe (StoredNeeded.emit src words)
    let kept := match fresh with
     | .error e => (toString false,toString false,e)
     | .ok m => (toString (old.1 == m.1),toString (old.2 == m.2),"")
    IO.println (repr (file,i,same,decide (StoredNeeded.Licensed src words ss),kept))
