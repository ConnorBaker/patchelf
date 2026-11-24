import Editor.Section

namespace Editor.KeepPrefix
open Header (Area Entry le)

private def ensure (b : Bool) (s : String) : Except String Unit :=
  if b then pure () else throw s

/-- Keep the counted relative prefix as unused dynstr contents while
    transporting the original, complete RELA table to readable padding. -/
def prepare (src : ByteArray) : Except String ByteArray := do
  let f := Header.format src
  let rd := f.read src
  ensure (Header.editFormat src && (← rd 18 2) == 183) "AArch64 LE64"
  let (ph,ps) ← Section.rows src true
  let (sh,ss) ← Section.rows src false
  let str ← Section.namedEntry src ".dynstr".toUTF8
  let rel ← Section.namedEntry src ".rela.dyn".toUTF8
  let dyn ← Section.namedEntry src ".dynamic".toUTF8
  let some p := ps.find? fun l => l.kind == 1 && l.file.covers rel.file && l.file.covers str.file
    | throw "one readable segment"
  let mut tags : List (Nat × Nat) := []
  for i in [:dyn.file.len/16] do
    let atRow := dyn.file.pos+16*i
    let tag ← rd atRow 8
    if tag == 0 then break
    tags := (tag,atRow+8) :: tags
  let loc := fun (k : Nat) => (tags.lookup k).elim (Except.error s!"missing tag {k}") Except.ok
  let get := fun (k : Nat) => do rd (← loc k) 8
  let count ← get 0x6ffffff9
  let protectedEnd := rel.file.pos+24*count
  let prefixBytes : Area := ⟨str.file.stop,protectedEnd-str.file.stop⟩
  ensure (count > 0 && protectedEnd < rel.file.stop && (← rd (protectedEnd-1) 1) == 0 &&
    str.file.stop ≤ rel.file.pos && rel.va-str.va == rel.file.pos-str.file.pos &&
    (← get 7) == rel.va && (← get 8) == rel.file.len && (← get 9) == 24 &&
    (← get 5) == str.va && (← get 10) == str.file.len &&
    ss.all (fun s => s.base == rel.base || s.kind == 8 || !s.file.overlaps prefixBytes)) "pool and RELA geometry"
  let some t := Header.readableTail? src ps ss [ph,sh] rel p rel.file.len false 0 true
    | throw "no aligned readable room"
  let some idx := ss.findIdx? (·.base == rel.base) | throw "missing RELA"
  let mut ws := t.writes
  for s in ss do
    if s.kind == 2 || s.kind == 11 then
      for i in [:s.file.len/24] do
        let pos := s.file.pos+24*i
        if (← rd (pos+6) 2) == idx then
          ensure (s.kind == 2 && (← rd (pos+4) 1)%16 == 3 && (← rd (pos+8) 8) == rel.va) "other RELA owner"
          ws := (pos+8,le t.va) :: ws
  let n := protectedEnd-str.file.pos
  return Header.emit src ([(rel.base+16,le t.va),(rel.base+24,le t.pos),((← loc 7),le t.va),
    (t.pos,rel.file.bytes src),(protectedEnd,ByteArray.mk (Array.replicate (rel.file.stop-protectedEnd) 0)),
    (str.base+32,le n),((← loc 10),le n)] ++ ws)

end Editor.KeepPrefix
