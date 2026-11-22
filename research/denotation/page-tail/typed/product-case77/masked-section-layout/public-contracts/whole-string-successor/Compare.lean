import Former
open Patchelf Elf CLI
private def reason : Except String ByteArray → String
  | .ok b => s!"ok {b.size}"
  | .error e => e
def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    let pe ← IO.ofExcept ((parse src).mapError parseErrorMessage)
    let set : Options := {forceRpath:=true}
    for raw in [("$ORIGIN/../lib/long-directory-name").toUTF8,"/original/long".toUTF8, ByteArray.mk #[90,0,75]] do
      let old := BeforePool.separateOrdinaryPool set src pe.elf raw
      let new := separateOrdinaryPool set src pe.elf raw
      let same := match old,new with
        | .error a,.error b => a==b
        | .ok a,.ok b => a==b
        | _,_ => false
      IO.println s!"{(System.FilePath.mk file).fileName.getD file} {raw.size} {reason old} | {reason new} | identical={same}"
