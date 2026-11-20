module

public import Patchelf.Elf.ClassPlacement
public import Patchelf.Elf.DynamicSection

@[expose] public section
namespace Patchelf.Elf.ClassView

/-- The upstream reader chooses the first occurrence; glibc's dynamic-info
    reader chooses the last. An absent tag uses the following spare slot. -/
def flagPositions (rows : Array α) (isFlag : α → Bool) : List Nat :=
  let first := rows.findIdx isFlag
  let last := ((Array.range rows.size).findRev? (fun i => (rows[i]?).any isFlag)).getD first
  [first,last].eraseDups

/-- The exact ordered row update consumed by the scalar writer below. -/
def noDefaultRows (rows : Array (Nat × Nat)) (positions : List Nat) : Array (Nat × Nat) :=
  positions.foldl (fun out i =>
    match out[i]? with
    | some (tag,value) => out.set! i (tag,(DynamicSection.noDefaultLibFlags value.toUInt64).toNat)
    | none => out.push (DynTag.flags1.encodeU64.toNat,0x800)) rows

/-- Select the same complete table through the named section and the loader's
    PT_DYNAMIC address. Preserve middle rows and slot-relative processor tags;
    set the first and last active DT_FLAGS_1, or append in a spare. -/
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
  let positions := flagPositions rows (fun r => r.1 == tag)
  let expected := noDefaultRows rows positions
  if expected == rows then return input
  let mut out := input
  for i in positions do
    if rows[i]? == expected[i]? then continue
    let base := s.file.pos + i*f.dynamic.size
    let adding := i == rows.size
    if adding then f.checkSpare input s.file i
    let changed := if adding then Span.mk base f.dynamic.size else f.dynamic.locate .value base
    -- RELRO describes permissions; the other elected payloads still own bytes.
    need (!v.ehdr.overlaps changed && !v.pht.overlaps changed && !v.sht.overlaps changed &&
      v.sections.zipIdx.all (fun (other,j) => j == si || other.kind == 8 || !other.file.overlaps changed) &&
      v.segments.zipIdx.all (fun (other,j) => j == pi || other.kind == 1 ||
        other.kind == 0x6474e552 || !other.file.overlaps changed)) "flags overlap retained ELF data"
    if adding then out ← f.put out f.dynamic base .tag tag
    out ← f.put out f.dynamic base .value expected[i]!.2
  need ((← f.rows out s.file) == expected) "target dynamic flags differ"
  return out

end Patchelf.Elf.ClassView
