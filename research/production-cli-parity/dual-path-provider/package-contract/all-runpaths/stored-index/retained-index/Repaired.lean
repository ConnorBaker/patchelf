import Stored
open Patchelf.Elf ClassView StoredNeeded StoredRunpath RetagPackage PackageRpath.Action PackageRpath.Stored

def main (args : List String) : IO Unit := do
  for f in args do
    let src ← IO.FS.readBinFile f
    let ⟨(),_,r⟩ ← IO.ofExcept (original src)
    let value := (geometry r).value
    for (key,keep) in [("none",[]), ("low",[⟨value.pos,1⟩]), ("high",[⟨value.pos+1,1⟩]), ("both",[value])] do
      match construct src "Z".toUTF8 keep with
      | .error e => IO.println s!"{f}/{key} refused: {e}"
      | .ok b =>
        IO.FS.writeBinFile (f++"."++key) b.val
        let fresh ← IO.FS.readBinFile (f++"."++key)
        let mapped ← IO.ofExcept (RetagPackage.read fresh)
        let linked ← IO.ofExcept (linkedRead fresh)
        unless linked == mapped && SelectedPath.active mapped == some (15,"Z".toUTF8) do
          throw (IO.userError "wrong reopened paths")
        for h in keep do
          let old ← IO.ofExcept ((fetch h).run src)
          let new ← IO.ofExcept ((fetch h).run fresh)
          unless old==new do throw (IO.userError "changed retained read")
        IO.println s!"{f}/{key} accepted index {index r.head.v.format (value.bytes fresh)}"
