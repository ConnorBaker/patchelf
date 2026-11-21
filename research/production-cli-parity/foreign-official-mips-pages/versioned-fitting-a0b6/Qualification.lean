import Patchelf.Elf.ClassPathSlot
open Patchelf.Elf Patchelf.Elf.ClassView

/-- Replay the fitting branch's original acquisition and finite byte contract. -/
def qualification (src text : ByteArray) : Except String (Span × List Span × Bool) := do
  let v ← view src
  let dyn ← v.section src ".dynamic"
  let pool ← v.section src ".dynstr"
  let rows ← v.format.rows src dyn.file
  let strings := StringTable.mk (pool.file.bytes src)
  let i ← replacementRow rows strings none text
  let some (_,idx) := rows[i]? | throw "missing original path"
  let some old := strings.lookup idx | throw "missing original spelling"
  let slot : Span := ⟨pool.file.pos+idx,old.size+1⟩
  let patch := rewritePathRange (slot.bytes src) 0 old.size text
  let rs := (← mipsFitReads v src dyn pool slot).filter (·.overlaps slot)
  let ws := [(slot,patch)]
  let conflicts := rs.filter fun r => !decide (StoredNeeded.Licensed src ws [r])
  return (slot,conflicts.eraseDups,decide (StoredNeeded.Licensed src ws rs))

theorem licensedSourceMeaning {src patch : ByteArray} {slot : Span} {rs : List Span}
    (h : StoredNeeded.Licensed src [(slot,patch)] rs) :
    DynamicRows.write src [(slot,patch)] rs = .ok (StoredNeeded.emit src [(slot,patch)]) ∧
    slot.bytes (StoredNeeded.emit src [(slot,patch)]) = patch ∧
    ∀ r ∈ rs, r.bytes (StoredNeeded.emit src [(slot,patch)]) = r.bytes src :=
  ⟨DynamicRows.write_useful h, StoredNeeded.emit_word h (by simp), fun _ hr => StoredNeeded.emit_read h hr⟩

def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    let result := qualification src "$ORIGIN/libs".toUTF8
    match result with
    | .ok (slot,conflicts,ok) =>
      IO.println s!"{System.FilePath.fileName file} {slot.pos}:{slot.len} {ok} {conflicts.map fun s => (s.pos,s.len)}"
    | .error why => IO.println s!"{System.FilePath.fileName file} refused {why}"
