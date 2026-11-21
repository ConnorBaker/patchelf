import RetainedMove
open Patchelf Elf ClassView MappedPathSet PoolSource SingleSource DirectRelocations

def main (args : List String) : IO Unit := do
  let [f] := args | throw (IO.userError "ELF input")
  let src ← IO.FS.readBinFile f
  let out ← IO.FS.readBinFile (f++".out")
  let q ← IO.ofExcept (acquire src "$ORIGIN/../lib".toUTF8 true)
  let old ← IO.ofExcept (view src)
  let new ← IO.ofExcept (view out)
  let #[d] := old.dynamicExtents src old.pht.pos | throw (IO.userError "missing DYNAMIC")
  let #[t] := new.dynamicExtents out new.pht.pos | throw (IO.userError "missing target DYNAMIC")
  let rs ← IO.ofExcept (old.activeRuntimeRows src d.pos d.len none)
  let ys ← IO.ofExcept (new.activeRuntimeRows out t.pos t.len none)
  let cs := fun (r : Rows) => tags.map fun k => (k,(coord r k).toOption.join)
  IO.println s!"DYNAMIC va,length {d.pos},{d.len} -> {t.pos},{t.len}. All coordinates equal: {cs rs == cs ys}"
  IO.println s!"Original coordinates {repr (cs rs)}"
  for (k,len) in roles do
    let some va ← IO.ofExcept (coord rs k) | continue
    let n ← IO.ofExcept (required rs len)
    let a ← IO.ofExcept (old.backing src va n)
    let next ← IO.ofExcept (new.backing out va n)
    let edits := q.p.words.filter fun w => a.overlaps w.1
    let changed := (Array.range n).filter fun i => src[a.pos+i]? != out[next.pos+i]?
    IO.println s!"role {k} va {va} n {n} source {a.pos} final {next.pos} enrolled {q.p.reads.contains a} overlaps {edits.length} changed-relative-bytes {repr changed}"
