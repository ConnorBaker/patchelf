import Unchanged
open Patchelf Elf CLI
#eval show IO Unit from do
  for file in ["add-needed-anchor.2","add-needed-anchor-stripped.2","ordinary.2"] do
    let src ← IO.FS.readBinFile file
    for (old,name) in [("libfoo.so","libfoo.so"),("absent.so","libbar.so"),("libfoo.so","libbar.so")] do
      let r := ReplaceSource.unchanged src old.toUTF8 name.toUTF8
      IO.println s!"{file} {old}->{name}: {repr (r.map (fun x => x.val==src))}"
