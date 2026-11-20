import OriginalGeometry
import CompactFields
import Std.Do.Triple.SpecLemmas
namespace Patchelf.Elf.ResolutionCache.Phases
open Std.Do ClassView StoredNeeded
private theorem triple_ok (x : Except String α) (P : Prop) (Q : α → Prop) :
    Triple x (⌜P⌝) (post⟨fun y => ⌜Q y⌝, fun _ => ⌜True⌝⟩) ↔
      (P → ∀ y, x = .ok y → Q y) := by
  cases x with
  | error err => change (P → True) ↔ _; simp
  | ok value => change (P → Q value) ↔ _; simp

theorem sectionRows_capture (src : ByteArray) (e : ElfFile) (note sh i : Nat)
    (initial final : Bounded src) (allowed : Bool)
    (inside : i < e.sections.size) (survives : i ≠ note)
    (table : sh+e.sections.size*64 ≤ src.size)
    (run : sectionRows (put src) e src note sh initial = .ok (final,allowed)) :
    ∃ ok bytes, compactRow e src (src.extract (sh+i*64) (sh+(i+1)*64)) note
      (sh+(if i<note then i else i-1)*64) = .ok (ok,bytes) ∧ bytes.size = 64 ∧
      ((⟨sh+(if i<note then i else i-1)*64,64⟩ : Span),bytes) ∈ final.val := by
  let Recorded (state : Bounded src) : Prop := ∃ ok bytes,
    compactRow e src (src.extract (sh+i*64) (sh+(i+1)*64)) note
      (sh+(if i<note then i else i-1)*64) = .ok (ok,bytes) ∧ bytes.size = 64 ∧
      ((⟨sh+(if i<note then i else i-1)*64,64⟩ : Span),bytes) ∈ state.val
  let body : Nat → MProd Bool (Bounded src) → Except String (ForInStep (MProd Bool (Bounded src))) := fun j state => do
    if j == note then pure (.yield state) else
    let (yes,b) ← compactRow e src (src.extract (sh+j*64) (sh+(j+1)*64)) note
      (sh+(if j<note then j else j-1)*64)
    pure (.yield (MProd.mk (state.fst && yes) (put src state.snd
      (sh+(if j<note then j else j-1)*64) b)))
  let inv : Invariant ([:e.sections.size]).toList (MProd Bool (Bounded src)) (.except String .pure) :=
    post⟨fun p => ⌜i ∈ p.1.prefix → Recorded p.2.snd⌝, fun _ => ⌜True⌝⟩
  have spec := Spec.forIn_range (xs:=[:e.sections.size]) (init:=MProd.mk true initial)
    (f:=body) inv (by
    intro pref cur suff h state
    apply (triple_ok _ _ _).2
    intro old result executed
    dsimp only [body] at executed
    by_cases gone : cur = note
    · simp [gone,pure,Except.pure] at executed
      subst result
      dsimp [inv]
      simp only [List.mem_append, List.mem_singleton]
      intro member
      rcases member with before | same
      · exact old before
      · exact False.elim (survives (same.trans gone))
    · simp only [beq_iff_eq, gone, ↓reduceIte] at executed
      cases cr : compactRow e src (src.extract (sh+cur*64) (sh+(cur+1)*64)) note
        (sh+(if cur<note then cur else cur-1)*64) with
      | error err => simp [cr,bind,Except.bind] at executed
      | ok pair =>
        obtain ⟨yes,b⟩ := pair
        simp [cr, bind,Except.bind,pure,Except.pure] at executed
        subst result
        dsimp [inv]
        intro member
        rcases List.mem_append.mp member with before | same
        · obtain ⟨yes,bytes,recorded,size,member⟩ := old before
          refine ⟨yes,bytes,recorded,size,?_⟩
          change (⟨sh+(if i<note then i else i-1)*64,64⟩,bytes) ∈
            (if sh+(if cur<note then cur else cur-1)*64+b.size ≤ src.size then
            (⟨sh+(if cur<note then cur else cur-1)*64,b.size⟩,b)::state.snd.val else state.snd.val)
          by_cases fit : sh+(if cur<note then cur else cur-1)*64+b.size ≤ src.size
          · simpa only [fit,↓reduceIte] using List.mem_cons_of_mem _ member
          · simpa only [fit,↓reduceIte] using member
        · have eq : i = cur := by simpa using same
          subst cur
          have size : (src.extract (sh+i*64) (sh+(i+1)*64)).size = 64 := by
            rw [ByteArray.size_extract]; omega
          have bs := (compactRow_frame e src _ note _ (by omega) yes b cr).1
          rw [size] at bs
          have fit : sh+(if i<note then i else i-1)*64+b.size ≤ src.size := by
            rw [bs]; split <;> omega
          have fit64 : sh+(if i<note then i else i-1)*64+64 ≤ src.size := by omega
          exact ⟨yes,b,cr,bs,by simp [put,push,bs,fit64]⟩)
  have all := (triple_ok _ _ _).1 spec (by simp)
  change (forIn [:e.sections.size] (MProd.mk true initial) body >>= fun state =>
    pure (state.snd,state.fst)) = .ok (final,allowed) at run
  cases outcome : forIn [:e.sections.size] (MProd.mk true initial) body with
  | error err => simp [outcome,bind,Except.bind] at run
  | ok state =>
    have got := all state outcome
    simp [outcome, bind,Except.bind,pure,Except.pure] at run
    have same : state.snd = final := run.1
    simpa only [same] using got (by simpa [Std.Legacy.Range.toList, List.mem_range'] using inside)

end Patchelf.Elf.ResolutionCache.Phases
#print axioms Patchelf.Elf.ResolutionCache.Phases.sectionRows_capture
