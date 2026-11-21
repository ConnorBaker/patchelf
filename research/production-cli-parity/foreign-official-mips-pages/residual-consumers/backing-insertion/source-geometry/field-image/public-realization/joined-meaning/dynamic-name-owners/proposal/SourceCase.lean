import ScrubRights
import OriginalDomain
open Patchelf Elf ClassView Research.Growth
def resources (src raw : ByteArray) : Except String Unit := do
  let v ← view src
  let _ ← mipsGrowthProtection v src
  let b ← mipsPathSource v src false
  let o ← elect b
  let _ ← qualify o b raw (← o.v.dynamicStrings b) 4096
  let rows ← v.format.rows src (← v.section src ".dynamic").file
  let pool ← v.section src ".dynstr"
  let old := StringTable.mk (pool.file.bytes src)
  let next := StringTable.mk (o.pool.file.bytes b)
  for (k,i) in rows do
    if pathStringTag k && !pathTag k then
      let some n := old.lookup i | throw "unreadable selected name"
      need (next.lookup i == some n) "cleanup altered selected occurrence"
  return ()
def main (args : List String) : IO Unit := do
  for f in args do
    IO.ofExcept (resources (← IO.FS.readBinFile f) "$ORIGIN/libss".toUTF8)
    IO.println "original placement and nonpath lookup resources admitted"
