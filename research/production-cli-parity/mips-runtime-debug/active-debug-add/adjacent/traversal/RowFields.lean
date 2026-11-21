import Schedule
import ScalarOnly
namespace Patchelf.Elf.ClassView.DebugCapacityProof
open Patchelf.Research.ClassWrites
variable {f : Format}
theorem putRead {b a : ByteArray} {s : Schema} {k : Slot} {p x : Nat} (got : f.put b s p k x = .ok a) (j : Slot) :
    f.field a s p j = if j = k then x else f.field b s p j := by
  by_cases fit : Fits s p b.size k x
  · obtain ⟨a',g,_,read,_,_⟩ := scalar f b s p k x fit
    rw [got] at g
    exact (Except.ok.inj g).symm ▸ read j
  · exfalso
    unfold Fits at fit
    unfold Format.put at got
    simp only [Bool.and_eq_true,decide_eq_true_eq,Span.within] at got
    split at got
    · exact fit (by grind)
    · contradiction

theorem headFields {src : ByteArray} {pos : Nat} {x : Span × ByteArray} (got : f.stringWord src pos 21 0 = .ok x) :
    x.1 = ⟨pos,f.dynamic.size⟩ ∧ f.field x.2 f.dynamic 0 .tag = 21 ∧
      f.field x.2 f.dynamic 0 .value = 0 := by
  let row : Span := ⟨pos,f.dynamic.size⟩
  change (do let b ← f.put (row.bytes src) f.dynamic 0 .tag 21
                 return (row,← f.put b f.dynamic 0 .value 0)) = .ok x at got
  cases ht : f.put (row.bytes src) f.dynamic 0 .tag 21 with
  | error m => simp [ht,bind,Except.bind] at got
  | ok t =>
    cases hv : f.put t f.dynamic 0 .value 0 with
    | error m => simp [ht,hv,bind,Except.bind] at got
    | ok v =>
      simp [ht,hv,bind,Except.bind,pure,Except.pure] at got
      subst x
      exact ⟨rfl,by simpa using (putRead hv .tag).trans (by simpa using putRead ht .tag),
        by simpa using putRead hv .value⟩
end Patchelf.Elf.ClassView.DebugCapacityProof
