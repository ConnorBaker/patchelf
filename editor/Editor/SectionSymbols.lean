import Editor.NamedDynamic

namespace Editor.Dynamic
open Header (Area Entry Writes)

/-- A cursor in a declared allocated section, including its end. A consumer of a
    byte needs a strict interior bound for that access. -/
def transported? (base len value dest size limit : Nat) : Option Nat :=
  if base ≤ value ∧ value-base ≤ len ∧ value-base ≤ size ∧ dest+(value-base) < limit then
    some (dest+(value-base))
  else none

theorem transported_iff : transported? base len value dest size limit = some fresh ↔
    ∃ offset, value = base+offset ∧ offset ≤ len ∧ offset ≤ size ∧
      dest+offset < limit ∧ fresh = dest+offset := by
  unfold transported?
  split
  · rename_i h
    simp only [Option.some.injEq]
    constructor
    · intro eq
      exact ⟨value-base,by omega,h.2.1,h.2.2.1,h.2.2.2,eq.symm⟩
    · rintro ⟨offset,eq,_,_,_,freshEq⟩
      omega
  · simp only [reduceCtorEq,false_iff,not_exists]
    intro offset
    omega

def sectionSymbolFields (src : ByteArray) (sections : Array Entry) (sec : Entry)
    (sectionIndex va size : Nat) (held : List Area := []) (payload : Option ByteArray := none) : Except String Writes := do
  let keepsPositions := va == sec.va && sec.file.len ≤ size
  if keepsPositions && payload.isNone then return []
  let f := Header.format src
  let machine ← f.read src 18 2
  unless keepsPositions do
    let kind ← f.read src 16 2
    require ((kind == 2 || kind == 3) && (← f.read src (sec.base+8) f.width) &&& 2 != 0)
      "section-symbol transport requires allocated EXEC or DYN section"
  -- A section symbol denotes a position in its defining sec. Preserve that
  -- displacement. A link-editor relocation using it would also need transport.
  let mut fields : Writes := []
  let mut changed : List (Nat × Nat) := []
  for (s,table) in (if keepsPositions then [] else sections.toList.zipIdx) do
    if s.kind != 2 && s.kind != 11 then continue
    let stride := f.pick 16 24
    for i in [:s.file.len/stride] do
      let sym := s.file.pos+i*stride
      if (← f.read src (sym+f.pick 12 4) 1)%16 != 3 then continue
      let owner ← f.read src (sym+f.pick 14 6) 2
      require (owner != 0xffff) "extended section symbol owner"
      if owner != sectionIndex then continue
      require (s.kind == 2) "untransported dynamic section symbol"
      let field := sym+f.pick 4 8
      let old ← f.read src field f.width
      let some value := transported? sec.va sec.file.len old va size f.limit
        | throw "section symbol has no represented displacement"
      let w := f.putWord field 0 value
      require (Header.preserves src held [w]) "section-symbol value has another reader"
      require (sections.all fun r => r.base == s.base || r.kind == 8 || Header.preserves src [r.file] [w]) "section symbol has another file owner"
      if old != value then changed := (table,i) :: changed
      fields := w :: fields
  for r in sections do
    if r.file.len == 0 || (r.kind != 4 && r.kind != 9) then continue
    let applies := (← f.read src (r.base+f.pick 28 44) 4) == sectionIndex
    unless applies || changed.any (·.1 == r.info) do continue
    let stride := (if r.kind == 4 then 3 else 2)*f.width
    require ((← f.read src (r.base+f.pick 36 56) f.width) == stride && r.file.len%stride == 0) "invalid static relocation stride"
    for i in [:r.file.len/stride] do
      let cell := r.file.pos+i*stride
      let info ← f.read src (cell+f.width) f.width
      let radix := f.pick 256 (2^32)
      let typ := info%radix
      if info == 0 || (typ == 0 && ((machine == 3 && !f.wide) || (machine == 62 && f.wide))) then continue
      require (!changed.contains (r.info,info/radix)) "relocation uses moved section symbol"
      if applies then
        let some raw := payload | throw "relocation applies to changed section"
        let abs32 := (machine == 3 && !f.wide && typ == 1) || (machine == 62 && f.wide && typ == 10)
        require (va == sec.va && abs32) "untransported relocation target"
        let dest ← f.read src cell f.width
        let off := dest-sec.va
        require (sec.va ≤ dest && off+4 ≤ min sec.file.len raw.size) "relocation target outside section"
        if r.kind == 9 then
          require (raw.extract off (off+4) == src.extract (sec.file.pos+off) (sec.file.pos+off+4))
            "changed implicit relocation addend"
  return fields

/-- Changed section coordinates and their original section-symbol subscribers. -/
def sectionBinding (src : ByteArray) (ss : Array Entry) (s : Entry) (idx pos va size : Nat)
    (held : List Area := []) : Except String (Writes × Writes) := do
  let f := Header.format src
  let field off before after := if before == after then [] else [f.putWord s.base off after]
  return (field (f.rowAddress false) s.va va ++ field (f.rowSize false) s.file.len size ++
    field (f.rowOffset false) s.file.pos pos, ← sectionSymbolFields src ss s idx va size held)

end Editor.Dynamic
