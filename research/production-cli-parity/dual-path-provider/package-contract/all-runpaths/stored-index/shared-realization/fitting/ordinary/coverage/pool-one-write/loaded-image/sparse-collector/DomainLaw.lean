import Algebra
import FastOrigin
open Patchelf Elf ClassView
namespace ObjectDomain
open EffectiveCell ObjectBlocks

def Readable (ls : List LoadPages) (size x : Nat) : Prop := (initialOffset ls size x).isOk = true

def Allowed (ls : List LoadPages) (size : Nat) (ab : Nat × Nat) : Prop :=
  ab.1 = ab.2 ∨ match initialByte ls ab.1 with
    | .missing => False
    | .zero => True
    | .file off => off+(ab.2-ab.1) ≤ Layout.roundUp size 4096

theorem order (inCuts : (a,b) ∈ (cuts ls s).zip ((cuts ls s).drop 1)) : a ≤ b := by
  obtain ⟨pre,post,h⟩ := zipped inCuts
  have sorted : (cuts ls s).Pairwise (· ≤ ·) := by
    unfold cuts
    simpa using List.pairwise_mergeSort (le := fun x y : Nat => decide (x ≤ y))
      (by intro x y z h k; simp at *; omega) (by intro x y; simp; omega) _
  rw [h,List.pairwise_append] at sorted
  exact (List.pairwise_cons.mp sorted.2.1).1 _ (by simp)

theorem cell_iff (h : (a,b) ∈ (cuts ls s).zip ((cuts ls s).drop 1)) :
    Allowed ls size (a,b) ↔ ∀ y, a ≤ y → y < b → Readable ls size y := by
  have ord := order h
  by_cases e : a=b
  · simp [Allowed,e]; intro y l r; omega
  · have span : a < b := by omega
    cases hp : initialByte ls a with
    | missing =>
      simp only [Allowed,e,hp,false_or]
      constructor
      · exact False.elim
      · intro all
        have x := all a (Nat.le_refl _) span
        simp [Except.isOk,Except.toBool,Readable, offsetMissing h hp (Nat.le_refl _) span] at x
    | zero =>
      simp only [Allowed,e,hp,false_or,true_iff]
      intro y lo hi
      simp [Except.isOk,Except.toBool,Readable,offsetZero h hp lo hi]
    | file off =>
      simp only [Allowed,e,hp,false_or]
      constructor
      · intro bound y lo hi; simp [Except.isOk,Except.toBool,Readable,offsetFile h hp lo hi bound]
      · intro all
        by_cases bound : off+(b-a) ≤ Layout.roundUp size 4096
        · exact bound
        · have fail := fileFailure h span hp (show Layout.roundUp size 4096 < off+(b-a) by omega)
          have must := all (b-1) (by omega) (by omega)
          simp [Except.isOk,Except.toBool,Readable,fail] at must

theorem cells_iff :
    (∀ ab ∈ (cuts ls s).zip ((cuts ls s).drop 1), Allowed ls size ab) ↔
    ∀ y, s.pos ≤ y → y < s.pos+s.len → Readable ls size y := by
  constructor
  · intro all y low high
    obtain ⟨a,b,mem,lo,hi⟩ := covers ls s low high
    exact (cell_iff mem).mp (all _ mem) _ lo hi
  · intro all ab mem
    rcases ab with ⟨a,b⟩
    have ab := List.of_mem_zip mem
    have low := members ab.1
    have high := members (List.mem_of_mem_drop ab.2)
    apply (cell_iff mem).mpr
    intro y lo hi
    exact all _ (by omega) (by omega)

end ObjectDomain

namespace ObjectDomain
open EffectiveCell ObjectBlocks

def ignore (n : Nat) : Consumer n Unit where
  empty := ()
  assign _ _ _ _ _ _ := ()

private theorem visit_unit (xs : List α) (step : (x : α) → x ∈ xs → Unit → Except String Unit) :
    (visit xs () step).isOk = true ↔ ∀ x h, (step x h ()).isOk = true := by
  induction xs with
  | nil => simp [visit, Except.isOk, Except.toBool]; rfl
  | cons x xs ih =>
    simp only [visit,List.forIn'_cons]
    cases first : step x List.mem_cons_self () with
    | error e =>
      constructor
      · intro impossible; cases impossible
      · intro all; have bad := all x List.mem_cons_self; rw [first] at bad; cases bad
    | ok v =>
      cases v
      change (visit xs () (fun a h => step a (List.mem_cons_of_mem x h))).isOk = true ↔ _
      rw [ih]
      constructor
      · intro all a mem
        rcases List.mem_cons.mp mem with eq | rest
        · subst a; rw [first]; rfl
        · exact all a rest
      · intro all a h; exact all _ (List.mem_cons_of_mem x h)

private theorem paint_unit (s : Span) (src : ByteArray) (off : Nat)
    (ha : s.pos ≤ a ∧ a ≤ s.pos+s.len) (hb : s.pos ≤ b ∧ b ≤ s.pos+s.len) :
    paint s src off ha hb (ignore s.len) () = .ok () := by
  have ok : (paint s src off ha hb (ignore s.len) ()).isOk = true := by
    unfold paint
    simp only [visit,Std.Legacy.Range.forIn'_eq_forIn'_range']
    apply (visit_unit _ _).mpr
    intro k hk
    dsimp only [Id.run]
    split <;> rfl
  cases h : paint s src off ha hb (ignore s.len) () with
  | error why => rw [h] at ok; cases ok
  | ok u => cases u; rfl
end ObjectDomain

namespace ObjectDomain
open EffectiveCell ObjectBlocks

private theorem cell_unit (ls : List LoadPages) (s : Span) (src : ByteArray)
    (ab : Nat × Nat) (inside) :
    (cell ls s src (ignore s.len) ab inside ()).isOk = true ↔ Allowed ls src.size ab := by
  rcases ab with ⟨a,b⟩
  by_cases eq : a=b
  · simp [cell,Allowed,eq,Except.isOk,Except.toBool]; rfl
  · cases h : initialByte ls a with
    | missing => simp [cell,Allowed,eq,h,Except.isOk,Except.toBool] <;> rfl
    | zero => simp [cell,Allowed,eq,h,Except.isOk,Except.toBool] <;> rfl
    | file off =>
      by_cases ok : off+(b-a) ≤ Layout.roundUp src.size 4096
      · simp [cell,Allowed,eq,h,need,ok,paint_unit,Except.isOk,Except.toBool]
      · simp [cell,Allowed,eq,h,need,ok,Except.isOk,Except.toBool] <;> rfl

private theorem visit_cells (ls : List LoadPages) (s : Span) (src : ByteArray) :
    (visit ((cuts ls s).zip ((cuts ls s).drop 1)) () (cell ls s src (ignore s.len))).isOk = true ↔
    ∀ y, s.pos ≤ y → y < s.pos+s.len → Readable ls src.size y := by
  rw [visit_unit, ← cells_iff]
  exact forall_congr' fun ab => forall_congr' fun h => cell_unit ls s src ab h

def lastCover (ls : List LoadPages) (s : Span) : Bool :=
  (ls.reverse.find? fun p => p.fileVA.overlaps s || p.zeroVA.overlaps s).any fun p =>
    p.readable && p.zeroVA.pos ≤ s.pos && s.pos+s.len ≤ p.zeroVA.pos+p.zeroVA.len

theorem unitDomain (v : View) (src : ByteArray) (ls : List LoadPages) (s : Span) :
    (traverse v src ls s (ignore s.len)).isOk = true ↔
      s.pos+s.len ≤ 256^v.format.word ∧
      (lastCover ls s = true ∨ ∀ y, s.pos ≤ y → y < s.pos+s.len → Readable ls src.size y) := by
  unfold traverse lastCover
  by_cases bound : s.pos+s.len ≤ 256^v.format.word
  · simp only [need,bound,decide_true,if_true,pure_bind,true_and]
    cases pick : ls.reverse.find? (fun p => p.fileVA.overlaps s || p.zeroVA.overlaps s) with
    | none => simpa using visit_cells ls s src
    | some page =>
      dsimp only [Option.any]
      by_cases good : (page.readable && decide (page.zeroVA.pos ≤ s.pos) &&
          decide (s.pos+s.len ≤ page.zeroVA.pos+page.zeroVA.len)) = true
      · simp only [good,if_true,true_or,iff_true]; rfl
      · simpa only [good,Bool.false_eq_true,if_false,false_or] using visit_cells ls s src
  · simp [need,bound]; rfl
end ObjectDomain

namespace ObjectDomain
open EffectiveCell ObjectBlocks

theorem coverReads (cover : lastCover ls s = true) (lo : s.pos ≤ y) (hi : y < s.pos+s.len) :
    Readable ls size y := by
  unfold lastCover at cover
  cases pick : ls.reverse.find? (fun p => p.fileVA.overlaps s || p.zeroVA.overlaps s) with
  | none => simp [pick] at cover
  | some p =>
    simp only [pick,Option.any] at cover
    have z := FastOrigin.covering pick cover (show y-s.pos < s.len by omega)
    rw [show s.pos+(y-s.pos) = y by omega] at z
    simp [Readable,initialOffset,z]; rfl

private theorem mapOk (r : Except ε α) (f : α → β) :
    (f <$> r).isOk = r.isOk := by cases r <;> rfl

theorem onOriginal (v : View) (src : ByteArray) (ls : List LoadPages) (s : Span) (act : Consumer s.len σ) :
    (traverse v src ls s act).isOk = true ↔
      s.pos+s.len ≤ 256^v.format.word ∧ ∀ y, s.pos ≤ y → y < s.pos+s.len → Readable ls src.size y := by
  let discard := fun _ : σ => ()
  have h : Hom act (ignore s.len) discard := ⟨rfl,by intros; rfl⟩
  have eq := congrArg Except.isOk (traverse_hom h v src ls)
  rw [mapOk] at eq
  rw [eq,unitDomain]
  constructor
  · rintro ⟨bound,hits | reads⟩
    · exact ⟨bound,fun _ lo hi => coverReads hits lo hi⟩
    · exact ⟨bound,reads⟩
  · rintro ⟨bound,reads⟩; exact ⟨bound,Or.inr reads⟩
end ObjectDomain
#print axioms ObjectDomain.onOriginal
