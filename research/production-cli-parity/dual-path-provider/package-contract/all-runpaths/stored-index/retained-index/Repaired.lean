import Stored
open Patchelf.Elf ClassView StoredNeeded StoredRunpath RetagPackage PackageRpath.Action PackageRpath.Stored

def main (args : List String) : IO Unit := do
  for f in args do
    let src ← IO.FS.readBinFile f
    let ⟨(),_,_,r⟩ ← IO.ofExcept (original src)
    let value := (geometry r).value
    for (key,keep) in [("none",[]), ("low",[⟨value.pos,1⟩]), ("high",[⟨value.pos+1,1⟩]), ("both",[value])] do
      match construct src "Z".toUTF8 keep with
      | .error e => IO.println s!"{f}/{key} refused: {e}"
      | .ok b =>
        IO.FS.writeBinFile (f++"."++key) b.val
        let fresh ← IO.FS.readBinFile (f++"."++key)
        let mapped ← IO.ofExcept (RetagPackage.read fresh)
        let linked ← IO.ofExcept (linkedRead fresh)
        let oldMapped ← IO.ofExcept (RetagPackage.read src)
        let oldLinked ← IO.ofExcept (linkedRead src)
        if f == "split" then
          unless oldMapped.contains (1,"libc.so.6".toUTF8) && oldLinked.contains (1,"libq.so.6".toUTF8) &&
              oldMapped != oldLinked do throw (IO.userError "wrong independent original readings")
        let resolve := fun (xs : Array (Nat × ByteArray)) => (rowsFor "Z".toUTF8 xs.toList).1.toArray
        unless mapped == resolve oldMapped && linked == resolve oldLinked &&
            SelectedPath.active mapped == some (15,"Z".toUTF8) && SelectedPath.active linked == some (15,"Z".toUTF8) do
          throw (IO.userError "wrong reopened paths")
        for h in keep do
          let old ← IO.ofExcept ((fetch h).run src)
          let new ← IO.ofExcept ((fetch h).run fresh)
          unless old==new do throw (IO.userError "changed retained read")
        IO.println s!"{f}/{key} accepted index {index r.head.v.format (value.bytes fresh)}"
