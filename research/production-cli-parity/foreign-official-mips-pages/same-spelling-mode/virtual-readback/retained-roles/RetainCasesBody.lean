import RetainSource
open Patchelf Elf ClassView StoredNeeded
set_option maxRecDepth 10000
set_option maxHeartbeats 0
private def trial (src : ByteArray) (tag : Nat) (mode : tag=15∨tag=29) : Except String Nat := do
  let s ← ModeWitness.acquire src "/nonexistent".toUTF8 tag
  let c ← ModeVirtual.capture s
  let _ ← ModeVirtual.retainSource s c mode
  return c.worlds.length
private def retainCases (paths : List String) : IO Unit := do
  for path in paths do
    let src ← IO.FS.readBinFile path
    IO.println s!"{(System.FilePath.fileName path).getD ""} mode15={repr (trial src 15 (by decide))} mode29={repr (trial src 29 (by decide))}"
