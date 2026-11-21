import Patchelf.Elf.ClassPathSlot
open Patchelf Elf ClassView
def main (args : List String) : IO Unit := do
  let [source,dest,expected] := args | throw (IO.userError "source dest true|false")
  let s ← IO.FS.readBinFile source
  let t ← IO.FS.readBinFile dest
  let raw := "$ORIGIN/libss".toUTF8
  let a ← IO.ofExcept (mipsGrowthVersions s (some (15,raw)))
  let b ← IO.ofExcept (mipsGrowthVersions t none)
  let c ← IO.ofExcept (mipsPathVersions s)
  let d ← IO.ofExcept (mipsPathVersions t)
  IO.println (a==b,c==d)
  unless (a==b)==(expected=="true") && c==d do throw (IO.userError "unexpected readback")
