import Patchelf.Elf.BootstrapPrefix
open Patchelf Elf ClassView BootstrapPrefix
def main (args : List String) : IO Unit := do
  let [path, loops] := args | throw (IO.userError "source loops")
  let buffer ← IO.FS.readBinFile path
  let mut distinct := 0
  let start ← IO.monoMsNow
  for i in [:loops.toNat!] do
    let b ← IO.ofExcept (insert buffer s!"$ORIGIN/b{i%2}".toUTF8)
    distinct := distinct + b.size
  IO.println (distinct,(← IO.monoMsNow)-start)
