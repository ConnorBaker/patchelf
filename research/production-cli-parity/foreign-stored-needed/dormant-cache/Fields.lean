import Word
import NoteMemoryView
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.ResolutionCache
open Patchelf.Elf.ClassView.DormantFrame

namespace DormantReview

private theorem unchanged_read (f : Format) (s w : Span) (b src : ByteArray)
    (lic : StoredNeeded.Licensed src [(w,b)] reads)
    (sep : s.len = 0 ∨ s.pos+s.len ≤ w.pos ∨ w.pos+w.len ≤ s.pos) :
    f.read (StoredNeeded.emit src [(w,b)]) s.pos s.len = f.read src s.pos s.len := by
  apply read_congr
  intro j hj
  by_cases enough : s.pos+j < src.size
  · let byte : Span := ⟨s.pos+j,1⟩
    have hex : StoredNeeded.Licensed src [(w,b)] [byte] := by
      refine ⟨lic.1, ?_⟩
      intro t ht
      obtain rfl : t = byte := List.mem_singleton.mp ht
      refine ⟨by dsimp [byte]; omega, ?_⟩
      intro z hz k hk lt
      obtain rfl : z = (w,b) := List.mem_singleton.mp hz
      have len := (lic.1 (w,b) (by simp)).2.1
      have kb := k.isLt
      dsimp [byte] at hk lt len kb
      omega
    have eq := congrArg (fun a : ByteArray => a[0]?) (StoredNeeded.emit_read hex (List.mem_singleton_self _))
    simpa only [Span.bytes,byte,extract_at _ (s.pos+j) (s.pos+j+1) 0 (by omega),Nat.add_zero] using eq
  · simp [enough]

private theorem different (po row j : Nat) (slot : Slot) (other : j ≠ row ∨ slot ≠ .memorySize) :
    let f := Format.mk true false
    let w := f.program.locate .memorySize (po+row*56)
    let s := f.program.locate slot (po+j*56)
    s.len = 0 ∨ s.pos+s.len ≤ w.pos ∨ w.pos+w.len ≤ s.pos := by
  cases slot <;> simp +decide [Format.program, Format.word,Schema.locate] at * <;> omega

theorem program_override {src : ByteArray} {v : View} {p : Dormant} (vf : v.format = ⟨true,false⟩)
    (fit : p.size < 2^64) (lic : StoredNeeded.Licensed src (p.writes v) reads) (j : Nat) (slot : Slot) :
    v.format.field (StoredNeeded.emit src (p.writes v)) v.format.program (v.phBase j) slot =
      activatedProgram v src p.row p.size j slot := by
  unfold activatedProgram
  by_cases hit : j = p.row ∧ slot = .memorySize
  · obtain ⟨rfl,rfl⟩ := hit
    simp only [beq_self_eq_true, Bool.true_and]
    have mem : (Slot.memorySize == Slot.memorySize) = true := rfl
    simp only [mem,ite_true]
    unfold Dormant.writes Dormant.word at *
    simp only [vf,View.phBase] at *
    exact emitted_scalar src _ _ _ fit lic
  · have other : j ≠ p.row ∨ slot ≠ .memorySize := by grind
    have no : (j == p.row && slot == .memorySize) = false := by
      rcases other with h | h
      · simp [h]
      · have hs : (slot == .memorySize) = false := by cases slot <;> first | rfl | contradiction
        simp [hs]
    simp only [no,Bool.false_eq_true,ite_false]
    apply unchanged_read _ _ _ _ _ lic
    simpa [Dormant.word,View.phBase,vf,show (Format.mk true false).program.size = 56 from rfl] using different v.pht.pos p.row j slot other
end DormantReview
