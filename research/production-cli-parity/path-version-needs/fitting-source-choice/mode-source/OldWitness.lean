import OldQualify
open Patchelf Patchelf.Elf Patchelf.CLI OriginalComparison
def main (args : List String) : IO Unit := do
  let outdir :: files := args | throw (IO.userError "directory inputs")
  for filename in files do
    let src ← IO.FS.readBinFile filename
    let e := (← IO.ofExcept ((parse src).mapError reprStr)).elf
    let data := "$ORIGIN/providers".toUTF8
    for force in [false,true] do
      let opts : Options := {forceRpath := force}
      match qualify opts src data e with
      | .error err => IO.println (repr (filename,force,err))
      | .ok s =>
        let expected := StoredNeeded.emit src s.words
        let .ok (.bytes out) := replaceMultiplePathsBytes opts src e data | throw (IO.userError "writer")
        unless out == expected do throw (IO.userError "different output")
        let name := (System.FilePath.mk filename).fileName.getD "image"
        IO.FS.writeBinFile (System.FilePath.mk outdir / (name ++ (if force then "-15" else "-29"))) out
        IO.println (repr (filename,force,s.words.map (fun (r,bs) => (r.pos,r.len,bs.size)),
          s.reads.map (fun r => (r.pos,r.len)),out.size))
