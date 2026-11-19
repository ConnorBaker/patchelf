module

public import Patchelf.Elf.ClassPlacement
public import Patchelf.Elf.DynamicSection

@[expose] public section
namespace Patchelf.Elf.ClassView

/-- Select the same complete table through the named section and the loader's
    PT_DYNAMIC address. Keep old rows in their slots, including slot-relative
    processor tags. Set only the first active DT_FLAGS_1, or append in a spare. -/
def setNoDefaultLib (input : ByteArray) : Except String ByteArray := do
  let v ← view input
  let f := v.format
  let s ← v.section input ".dynamic"
  let si ← uniqueIndex v.sections (·.kind == 6) "dynamic section"
  let pi ← uniqueIndex v.segments (·.kind == 2) "dynamic program"
  let p := f.field input f.program (v.phBase pi)
  need (v.sections[si]? == some s && f.field input f.sectionTable (v.shBase si) .entrySize == f.dynamic.size &&
    p .offset == s.file.pos && p .fileSize == s.file.len && p .memorySize ≥ s.file.len && p .address == s.addr &&
    (← v.backing input s.addr s.file.len) == s.file) "runtime and section DYNAMIC differ"
  let rows ← f.rows input s.file
  let tag := DynTag.flags1.encodeU64.toNat
  let i := rows.findIdx (fun r => r.1 == tag)
  let old := (rows[i]?.map Prod.snd).getD 0
  let value := (DynamicSection.noDefaultLibFlags old.toUInt64).toNat
  if i < rows.size && old == value then return input
  let base := s.file.pos + i*f.dynamic.size
  let adding := i == rows.size
  if adding then f.checkSpare input s.file i
  let changed := if adding then Span.mk base f.dynamic.size else f.dynamic.locate .value base
  -- RELRO describes permissions at an address; it does not interpret its
  -- payload as another record. Other overlapping program payloads matter.
  need (!v.ehdr.overlaps changed && !v.pht.overlaps changed && !v.sht.overlaps changed &&
    v.sections.zipIdx.all (fun (other,j) => j == si || other.kind == 8 || !other.file.overlaps changed) &&
    v.segments.zipIdx.all (fun (other,j) => j == pi || other.kind == 1 ||
      other.kind == 0x6474e552 || !other.file.overlaps changed)) "flags overlap retained ELF data"
  let out ← if adding then f.put input f.dynamic base .tag tag else pure input
  let out ← f.put out f.dynamic base .value value
  let expected := if adding then rows.push (tag,value) else rows.set! i (tag,value)
  need ((← f.rows out s.file) == expected) "target dynamic flags differ"
  return out

end Patchelf.Elf.ClassView
