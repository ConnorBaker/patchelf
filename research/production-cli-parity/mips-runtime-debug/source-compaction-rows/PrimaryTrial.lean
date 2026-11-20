import PrimaryIdentity
open Patchelf.Elf.ClassView.MipsRemoval
def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    for (name,expected) in [("libfoo.so",true),("libc.so.6",false)] do
      let accepted := (Primary.capture src name.toUTF8).isOk
      unless accepted == expected do throw (IO.userError s!"unexpected source admission for {name}")
      IO.println (repr (name,accepted))
