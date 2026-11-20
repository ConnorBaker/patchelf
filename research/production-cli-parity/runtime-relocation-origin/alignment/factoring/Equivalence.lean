import Patchelf.Elf.ClassPlacement
namespace Patchelf.Elf.ClassView
def originalRuntimeRelocations (bs : ByteArray) : Except String (Format × Array RelocationTable) := do
  let v ← view bs
  let f := v.format
  let mut result := #[]
  for (seg,i) in v.segments.zipIdx do
    if seg.kind != 2 || seg.file.len == 0 then continue
    need (v.segments.countP (·.kind == 2) == 1) "ambiguous runtime DYNAMIC"
    let p := f.field bs f.program (v.phBase i)
    let rows ← f.rows bs (← v.backing bs (p .address) seg.file.len)
    let field := fun tag => do
      match rows.filter (·.1 == tag) with
      | #[] => pure none
      | #[(_,x)] => pure (some x)
      | _ => throw "ambiguous runtime relocation coordinate"
    let required := fun tag => do
      let some x ← field tag | throw "missing runtime relocation coordinate"
      return x
    for (tag,lenTag) in [(7,8),(17,18),(23,2),(36,35)] do
      let some addr ← field tag | continue
      let size ← required lenTag
      let kind ← if tag == 23 then required 20 else pure tag
      need (tag != 23 || kind == 7 || kind == 17) "unknown PLT relocation encoding"
      -- RELR packs an address or a bitmap into one word. REL has two words
      -- and RELA also carries its explicit addend.
      let stride := f.word * (if kind == 36 then 1 else if kind == 7 then 3 else 2)
      let entry ← field (if kind == 36 then 37 else if kind == 7 then 9 else 19)
      let count ← if tag == 23 || tag == 36 then pure none else field (if kind == 7 then 0x6ffffff9 else 0x6ffffffa)
      need (entry.all (· == stride) && size % stride == 0 && count.all (· ≤ size/stride))
        "invalid runtime relocation extent"
      let records ← if size == 0 then pure ByteArray.empty else pure ((← v.backing bs addr size).bytes bs)
      if kind == 36 then
        need (entry == some f.word && (size == 0 || f.read records 0 f.word % 2 == 0))
          "RELR needs a native word entry size and an initial address"
      result := result.push ⟨tag, kind, entry, count, records⟩
  return (f,result)
theorem runtimeRelocations_equivalent (bs : ByteArray) : originalRuntimeRelocations bs = runtimeRelocations bs  := by
  delta originalRuntimeRelocations runtimeRelocations
  dsimp (config := {iota := false}) only [runtimeRelocationTables, relocationCoordinates, relocationField]
  simp (config := {iota := false}) only [pure_bind, bind_assoc, bind_pure, bind_pure_comp, bind_map_left]
  rfl
#print axioms runtimeRelocations_equivalent
end Patchelf.Elf.ClassView
