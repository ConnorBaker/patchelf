import FlagEquations
open Patchelf.Elf
namespace Patchelf.Elf.ClassView
def oldNoDefaultRows (rows : Array (Nat × Nat)) (positions : List Nat) : Array (Nat × Nat) :=
  positions.foldl (fun out i =>
    match out[i]? with
    | some (tag,value) => out.set! i (tag,(DynamicSection.noDefaultLibFlags value.toUInt64).toNat)
    | none => out.push (DynTag.flags1.encodeU64.toNat,0x800)) rows

def oldClass (input : ByteArray) : Except String ByteArray := do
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
  let expected := oldNoDefaultRows rows positions
  if expected == rows then return input
  let mut words := []
  for i in positions do
    if rows[i]? == expected[i]? then continue
    let record := Span.mk (s.file.pos+i*f.dynamic.size) f.dynamic.size
    let mut bytes := record.bytes input
    if i == rows.size then
      f.checkSpare input s.file i
      bytes ← f.put bytes f.dynamic 0 .tag tag
    bytes ← f.put bytes f.dynamic 0 .value expected[i]!.2
    words := (record,bytes)::words
  -- Observe only existing bytes, retaining nominal span declarations in the PHT.
  let reads := (v.compactionReads s).map fun span =>
    ⟨min span.pos input.size,min span.len (input.size-span.pos)⟩
  let out ← (DynamicRows.write input words reads).mapError (fun _ => "flags overlap retained ELF data")
  need ((← f.rows out s.file) == expected) "target dynamic flags differ"
  return out


theorem classEq : oldClass = setNoDefaultLib := by
  have eq : oldNoDefaultRows = noDefaultRows := funext fun rows => funext fun positions =>
    (FlagEquations.words rows positions).symm
  unfold oldClass setNoDefaultLib
  rw [eq]
end Patchelf.Elf.ClassView
namespace Patchelf.CLI
def prevPhase (opts : Options) (st : FlagFileState) : FlagRun Unit := do
  let rows := st.parsed.elf.dynamic.getD #[]
  if (ClassView.flagPositions rows (·.tag == .flags1)).length > 1 then
    let out ← IO.ofExcept (ClassView.oldClass st.bytes)
    flagStep (.ok (.bytes out))
  else
    let i := rows.findIdx? (·.tag == .flags1)
    let flags := (i.bind (rows[·]?)).map (·.value) |>.getD 0
    let requested := DynamicSection.noDefaultLibFlags flags
    if flags != requested then
      flagStep (putDynamicRow opts st.bytes st.parsed.elf i ⟨.flags1, requested⟩)
def newPhase (opts : Options) (st : FlagFileState) : FlagRun Unit := do
  let rows := st.parsed.elf.dynamic.getD #[]
  if let [position] := ClassView.flagPositions rows (·.tag == .flags1) then
    let i := Option.guard (· < rows.size) position
    let flags := (rows[position]?).map (·.value) |>.getD 0
    let requested := DynamicSection.noDefaultLibFlags flags
    if flags != requested then
      flagStep (putDynamicRow opts st.bytes st.parsed.elf i ⟨.flags1, requested⟩)
  else
    let out ← IO.ofExcept (ClassView.setNoDefaultLib st.bytes)
    flagStep (.ok (.bytes out))

theorem phaseEq : prevPhase = newPhase := by
  funext opts st
  unfold prevPhase newPhase
  rw [ClassView.classEq]
  exact FlagEquations.dispatch (st.parsed.elf.dynamic.getD #[]) (·.tag == .flags1) DynEntry.value
    (do let out ← IO.ofExcept (ClassView.setNoDefaultLib st.bytes); flagStep (.ok (.bytes out)))
    (fun i value => do
      let old := value.getD 0
      let requested := DynamicSection.noDefaultLibFlags old
      if old != requested then flagStep (putDynamicRow opts st.bytes st.parsed.elf i ⟨.flags1,requested⟩))
end Patchelf.CLI
