import Patchelf.Main
open Patchelf Elf CLI ClassView
def _root_.firstRun (argv : List String) : IO Unit := do
  for n in argv do
    let src := "data/"++n
    let dst := src++".first"
    let rc ← _root_.main ["--add-needed","libfoo.so","--output",dst,src]
    let b ← IO.FS.readBinFile dst
    let second ← _root_.main ["--add-needed","libbar.so","--output",dst++".oldsecond",dst]
    IO.println s!"{n} {rc} {b.size} second {second} direct={repr ((checkedAddLayout b "libbar.so".toUTF8 4096 true (some .first)).map ByteArray.size)}"
#eval firstRun ["ordinary","large","add-needed-anchor","add-needed-anchor-stripped"]
