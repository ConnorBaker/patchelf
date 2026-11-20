import OriginalGeometry
import CompactNeed
import Std.Do.Triple.SpecLemmas
namespace Patchelf.Elf.ResolutionCache.Phases
open Std.Do ClassView StoredNeeded
private theorem triple_ok (x : Except String α) (P : Prop) (Q : α → Prop) :
    Triple x (⌜P⌝) (post⟨fun y => ⌜Q y⌝, fun _ => ⌜True⌝⟩) ↔
      (P → ∀ y, x = .ok y → Q y) := by
  cases x <;> simp [Triple, wp, Except.instWP._aux_1, ExceptT.run, Id.run, SPred.entails]

theorem sectionRows_member (src : ByteArray) (e : ElfFile) (note sh i : Nat)
    (initial final : Bounded src) (allowed ok : Bool) (bytes : ByteArray)
    (inside : i < e.sections.size) (survives : i ≠ note)
    (row : compactRow e src (src.extract (sh+i*64) (sh+(i+1)*64)) note
      (sh+(if i<note then i else i-1)*64) = .ok (ok,bytes))
    (fits : sh+(if i<note then i else i-1)*64+bytes.size ≤ src.size)
    (run : sectionRows (put src) e src note sh initial = .ok (final,allowed)) :
    ((⟨sh+(if i<note then i else i-1)*64,bytes.size⟩ : Span),bytes) ∈ final.val := by
  let w : Span × ByteArray := (⟨sh+(if i<note then i else i-1)*64,bytes.size⟩,bytes)
  let body : Nat → MProd Bool (Bounded src) → Except String (ForInStep (MProd Bool (Bounded src))) := fun j state => do
    if j == note then pure (.yield state) else
    let (yes,b) ← compactRow e src (src.extract (sh+j*64) (sh+(j+1)*64)) note
      (sh+(if j<note then j else j-1)*64)
    pure (.yield (MProd.mk (state.fst && yes) (put src state.snd
      (sh+(if j<note then j else j-1)*64) b)))
  let inv : Invariant ([:e.sections.size]).toList (MProd Bool (Bounded src)) (.except String .pure) :=
    post⟨fun p => ⌜i ∈ p.1.prefix → w ∈ p.2.snd.val⌝, fun _ => ⌜True⌝⟩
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
        · change w ∈ (if sh+(if cur<note then cur else cur-1)*64+b.size ≤ src.size then
            (⟨sh+(if cur<note then cur else cur-1)*64,b.size⟩,b)::state.snd.val else state.snd.val)
          by_cases fit : sh+(if cur<note then cur else cur-1)*64+b.size ≤ src.size
          · simpa only [fit,↓reduceIte] using List.mem_cons_of_mem
              (⟨sh+(if cur<note then cur else cur-1)*64,b.size⟩,b) (old before)
          · simpa only [fit,↓reduceIte] using old before
        · have eq : i = cur := by simpa using same
          subst cur
          rw [row] at cr
          cases cr
          simp [put,push,fits,w])
  have all := (triple_ok _ _ _).1 spec (by simp)
  change (forIn [:e.sections.size] (MProd.mk true initial) body >>= fun state =>
    pure (state.snd,state.fst)) = .ok (final,allowed) at run
  cases outcome : forIn [:e.sections.size] (MProd.mk true initial) body with
  | error err => simp [outcome,bind,Except.bind] at run
  | ok state =>
    have got := all state outcome
    simp [outcome, bind,Except.bind,pure,Except.pure] at run
    have same : state.snd = final := run.1
    simpa [w,same] using got (by simpa [Std.Legacy.Range.toList, List.mem_range'] using inside)

/-- Source-table bounds turn the actual VERNEED row outcome into its bounded assignment. -/
theorem sectionRows_verneed (src : ByteArray) (e : ElfFile) (note sh i : Nat)
    (initial final : Bounded src) (allowed : Bool)
    (inside : i < e.sections.size) (survives : i ≠ note)
    (table : sh+e.sections.size*64 ≤ src.size)
    (kind : Reader.readU32 (src.extract (sh+i*64) (sh+(i+1)*64)) 4 = 0x6ffffffe)
    (coherent : CountCoherent e (src.extract (sh+i*64) (sh+(i+1)*64)) note)
    (other : (Reader.readU32 (src.extract (sh+i*64) (sh+(i+1)*64)) 40).toNat ≠ note)
    (run : sectionRows (put src) e src note sh initial = .ok (final,allowed)) :
    ∃ b, ((⟨sh+(if i<note then i else i-1)*64,64⟩ : Span),b) ∈ final.val ∧
      Reader.readU32 b 44 = Reader.readU32 (src.extract (sh+i*64) (sh+(i+1)*64)) 44 ∧
      (Reader.readU32 b 40).toNat =
        (if (Reader.readU32 (src.extract (sh+i*64) (sh+(i+1)*64)) 40).toNat < note
        then (Reader.readU32 (src.extract (sh+i*64) (sh+(i+1)*64)) 40).toNat
        else (Reader.readU32 (src.extract (sh+i*64) (sh+(i+1)*64)) 40).toNat-1) := by
  have size : (src.extract (sh+i*64) (sh+(i+1)*64)).size = 64 := by
    rw [ByteArray.size_extract]
    omega
  obtain ⟨b,cr,bs,count,link⟩ := compactRow_verneed e src _ note
    (sh+(if i<note then i else i-1)*64) (by omega) kind coherent other
  have fits : sh+(if i<note then i else i-1)*64+b.size ≤ src.size := by
    rw [bs,size]
    split <;> omega
  refine ⟨b,?_,count,link⟩
  simpa only [bs,size] using sectionRows_member src e note sh i initial final allowed true b
    inside survives cr fits run
end Patchelf.Elf.ResolutionCache.Phases
#print axioms Patchelf.Elf.ResolutionCache.Phases.sectionRows_member
#print axioms Patchelf.Elf.ResolutionCache.Phases.sectionRows_verneed

