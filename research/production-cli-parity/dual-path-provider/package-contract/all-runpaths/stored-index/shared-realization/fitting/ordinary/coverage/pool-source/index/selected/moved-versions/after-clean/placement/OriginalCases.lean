import Ordinary
open Patchelf Elf ClassView MappedPathSet OriginalPlacement

def inspect (src raw : ByteArray) : Except String String := do
  let pe ← (parse src).mapError reprStr
  let source ← withOriginalRole src pe.elf pure
  let p ← withPool src source raw pure
  let (first,last,reads) ← acquire src source p.cut p.endVA p.alignment p.payload
  let addr ← versionPoolAddress src source p.cut p.endVA p.alignment p.payload
  let incompatible := fun a => reads.countP fun (v,b) =>
    v ≥ a && (p.payload[v-a]?).any (· != b)
  let mismatches := (List.range ((addr-first)/p.alignment)).map fun k => incompatible (first+k*p.alignment)
  let target ← realize src source raw true p addr >>= cleanAndValidate src pe.elf raw source
  let full ← CLI.moveOrdinaryPool src pe.elf raw true
  return s!"first={first} last={last} alignment={p.alignment} payload={p.payload.size} retained-byte-demands={reads.size} selected={addr} mismatched-at-selected={incompatible addr} smaller-tested={mismatches.length} smaller-with-zero-mismatches={mismatches.count 0} realized-bytes={target.size} complete-output-equality={target==full}"

def main (args : List String) : IO Unit := do
  let [source] := args | throw (IO.userError "source path")
  IO.println (← IO.ofExcept (inspect (← IO.FS.readBinFile source) "$ORIGIN/../lib".toUTF8))
