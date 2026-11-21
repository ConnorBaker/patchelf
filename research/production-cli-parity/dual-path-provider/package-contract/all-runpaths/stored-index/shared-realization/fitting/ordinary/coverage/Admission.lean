import FitSourceIngress
open Patchelf.Elf Patchelf.CLI PackageRpath.Fitting.Ingress

def main (args : List String) : IO Unit := do
  let dir :: sources := args | throw (IO.userError "expected output directory and source filenames")
  let w := "$ORIGIN/../lib".toUTF8
  for (s,i) in sources.zipIdx do
    let src ← IO.FS.readBinFile s
    let pe ← IO.ofExcept ((parse src).mapError reprStr)
    let canonical := match CanonicalFitting.select {forceRpath := true} src w pe.elf with
      | .ok _ => "eligible"
      | .error e => e
    let ingress ← match acquire src w true with
      | .ok r => do
        IO.FS.writeBinFile (System.FilePath.mk dir / toString i) r.val.2.2
        pure "eligible"
      | .error e => pure e
    IO.println s!"{i}\t{canonical}\t{ingress}"
