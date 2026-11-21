import Patchelf.Main
open Patchelf Elf CLI ClassView NeededReplacement
def run (args : List String) := do
  let ret ← _root_.main args
  if ret != 0 then throw (IO.userError (toString ret))
#eval do
  run ["--add-needed","libfoo.so","--output","first","anchor"]
  run ["--add-needed","libbar.so","--output","second","first"]
  let src ← IO.FS.readBinFile "second"
  IO.println s!"cursor={((OrderedAdd.dependencyCursor src).map fun (q : ClassView.Span) => (q.pos,q.len))}"
  let ps := [("libfoo.so".toUTF8,"libbar.so".toUTF8)]
  let out ← IO.ofExcept (checkedProvider src ps 4096)
  IO.FS.writeBinFile "old-checked" out
  run ["--replace-needed","libfoo.so","libbar.so","--output","new-actual","second"]
  IO.println s!"same={out == (← IO.FS.readBinFile "new-actual")}"
