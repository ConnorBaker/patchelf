import Patchelf.CLI.Flags

open Patchelf.Elf.ClassView
theorem optional_stage (input : ByteArray) (req : Option ByteArray) (v : Unit → Except String View) :
    stageInterpreter input req v = (do
      let some bytes := req | return input
      if bytes.isEmpty then return input
      (← v ()).setInterpreter input bytes) := by
  cases req with
  | none => rfl
  | some b => cases h : b.isEmpty <;> simp [stageInterpreter, h, Option.filter]

open Patchelf.Elf.ClassView
theorem index_selected (xs : Array α) (p : α → Bool) (role : String) (item : α) (i : Nat)
    (elected : xs.zipIdx.filter (fun x => p x.1) = #[(item,i)]) :
    uniqueIndex xs p role = .ok i := by
  unfold uniqueIndex
  have h := congrArg (Array.filterMap (fun x : α × Nat => some x.2)) elected
  dsimp only at h
  rw [Array.filterMap_filter] at h
  have result : xs.zipIdx.filterMap (fun (item,j) => if p item then some j else none) = #[i] := h
  rw [result]
  rfl

namespace Patchelf.Elf.ClassView
private def retainBefore (v : View) (source out : ByteArray)
    (changedSection changedProgram : Option Nat) : Except String Unit := do
  for (other, i) in v.sections.zipIdx do
    if some i != changedSection && other.kind != 8 && other.file.bytes source != other.file.bytes out then
      throw "interpreter edit changes another ELF section"
  for (other, i) in v.segments.zipIdx do
    if some i != changedProgram && other.kind != 1 && !(other.kind == 6 && other.file == v.pht) then
      unless other.file.within source.size && other.file.bytes source == other.file.bytes out do
        throw "interpreter edit changes another program payload"

theorem fitPayloads (v : View) (src out : ByteArray) (s p : Option Nat) :
    v.retainInterpreterPayloads src out s p = retainBefore v src out s p := by
  simp [View.retainInterpreterPayloads, retainBefore, Option.elim]

private def growBefore (v fresh : View) (source out : ByteArray) (pi : Nat) : Except String Unit := do
  for (other,i) in v.segments.zipIdx do
    if i != pi && other.kind != 1 && !(other.kind == 6 && other.file == v.pht) then
      let some target := fresh.segments[i]? | throw "missing retained program"
      need (other.file.within source.size && target.file.within out.size &&
        other.file.bytes source == target.file.bytes out) "interpreter edit changes another program payload"
theorem growPayloads (v fresh : View) (src out : ByteArray) (pi : Nat) :
    v.retainInterpreterPayloads src out none (some pi) (some fresh.segments) = growBefore v fresh src out pi := by
  simp [View.retainInterpreterPayloads, growBefore, Option.elim, need, apply_ite]
  rfl
end Patchelf.Elf.ClassView

open Patchelf.Elf.ClassView
private theorem bytes_eq {a b : ByteArray} (h : (a == b) = true) : a = b := by
  cases a; cases b; congr; exact eq_of_beq h

theorem prefix_eq (out operand : ByteArray) (pos len : Nat) :
    (out.extract pos (min (pos+operand.size) (pos+len)) == operand) =
      (decide (operand.size ≤ len) && out.extract pos (pos+operand.size) == operand) := by
  by_cases fits : operand.size ≤ len
  · simp [fits, Nat.min_eq_left (Nat.add_le_add_left fits pos)]
  · simp only [fits, decide_false, Bool.false_and, Nat.min_eq_right (by omega : pos + len ≤ pos + operand.size)]
    apply Bool.eq_false_iff.mpr
    intro h
    have size := congrArg ByteArray.size (bytes_eq h)
    rw [ByteArray.size_extract] at size
    omega

namespace Patchelf.Elf.ClassView
private def before (source out path : ByteArray) : Except String Unit := do
  let old ← view source
  let target ← view out
  let wanted := InterpSection.visible path
  let named ← target.section out ".interp"
  let operand := path.push 0
  need (operand.size ≤ named.file.len &&
    out.extract named.file.pos (named.file.pos+operand.size) == operand)
    "named .interp does not contain the requested interpreter operand"
  need ((← target.kernelInterpreter out) == wanted) "PT_INTERP does not designate the requested interpreter path"
  let pages ← phtWorlds old (fun i => old.format.field source old.format.program (old.phBase i)) .linuxMain
  let names ← interpreterWorldValues target out fun layers addr => do
    need (addr+wanted.size+1 ≤ 256^target.format.word) "mapped interpreter address overflow"
    let bytes ← target.runtimeBytes (some layers) out addr (wanted.size+1)
    need (bytes == wanted.push 0) "mapped PT_INTERP does not designate the requested interpreter path"
  need (pages.all fun p => names.any fun q => q.1 == p.1) "interpreter lost a supported LOAD page size"

theorem counted_exact (src out path : ByteArray) :
    checkInterpreterNames src out path = before src out path := by
  unfold checkInterpreterNames before
  simp only [show ∀ a b : ByteSlice, (a == b) = (a.toByteArray == b.toByteArray) from fun _ _ => rfl, slice_extract, ByteArray.extract_zero_size, prefix_eq]
end Patchelf.Elf.ClassView

#print axioms Patchelf.Elf.ClassView.counted_exact
#print axioms Patchelf.Elf.ClassView.growPayloads
#print axioms Patchelf.Elf.ClassView.fitPayloads
#print axioms optional_stage
#print axioms index_selected
