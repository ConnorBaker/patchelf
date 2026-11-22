import PrefixPublication
open Patchelf Elf CLI ClassView StoredNeeded EarlierRoot PrefixAdd

def main (argv : List String) : IO Unit := do
  let [file, dest] := argv | throw (IO.userError "expected source and destination")
  let src ← IO.FS.readBinFile file
  let arg := "x".toUTF8
  let v ← IO.ofExcept (view src)
  let decl ← IO.ofExcept (v.section src ".dynamic")
  let selected ← IO.ofExcept (active v src)
  let roots : List Root := selected.flatMap fun (page,roles) =>
    (List.range roles.length).map fun i => (page,i,⟨decl.addr,decl.file.len⟩)
  let layer := match PrefixAdd.original src arg dest file with
    | .error why => why
    | .ok _ => "original"
  match PrefixAdd.publication src arg dest file roots with
  | .error why => IO.println (repr (layer,why))
  | .ok o => IO.FS.writeBinFile dest (emit src o.q.ws); IO.println (repr (layer,"published",roots.length))
