import Patchelf.Elf.ClassPlacement
open Patchelf.Elf.ClassView
namespace EffectiveCell

def edges (p : LoadPages) :=
  [p.fileVA.pos,p.fileVA.pos+p.fileVA.len,p.zeroVA.pos,p.zeroVA.pos+p.zeroVA.len]

def advance (d : Nat) : InitialByte → InitialByte
  | .file off => .file (off+d)
  | other => other

private theorem sameHit (s : Span) (lo : s.pos ≤ x ↔ s.pos ≤ y)
    (hi : s.pos+s.len ≤ x ↔ s.pos+s.len ≤ y) :
    s.overlaps ⟨x,1⟩ = s.overlaps ⟨y,1⟩ := by
  simp [Span.overlaps, Nat.lt_succ_iff,lo,show x < s.pos+s.len ↔ y < s.pos+s.len by omega]

/-- Throughout an elementary cell, the final mapping either stays zero or inaccessible,
    or reads consecutive file bytes from its selected origin. -/
theorem affine (ls : List LoadPages) (order : x ≤ y)
    (same : ∀ e ∈ ls.flatMap edges, e ≤ x ↔ e ≤ y) :
    advance (y-x) (initialByte ls x) = initialByte ls y := by
  unfold initialByte
  apply List.foldl_rel (r := fun a b => advance (y-x) a = b) rfl
  intro l hl a b ab
  have ends (n) (mem : n ∈ edges l) := same n (List.mem_flatMap.mpr ⟨l,hl,mem⟩)
  have file := sameHit l.fileVA (ends _ (by simp [edges])) (ends _ (by simp [edges]))
  have fill := sameHit l.zeroVA (ends _ (by simp [edges])) (ends _ (by simp [edges]))
  by_cases z : l.zeroVA.overlaps ⟨x,1⟩ = true
  · rw [←fill,←file]; simp only [z,if_true]; cases l.readable <;> rfl
  · by_cases f : l.fileVA.overlaps ⟨x,1⟩ = true
    · have le : l.fileVA.pos ≤ x := by simp [Span.overlaps] at f; omega
      rw [←fill,←file]; simp only [z,f,Bool.and_true]
      cases l.hasFile <;> cases l.readable <;> first | exact ab | rfl | (simp [advance]; omega)
    · rw [←fill,←file]; simp only [z,if_false,Bool.eq_false_iff.mpr f,Bool.and_false,Bool.false_eq_true]
      exact ab
end EffectiveCell
#print axioms EffectiveCell.affine

namespace EffectiveCell

def cuts (ls : List LoadPages) (s : Span) :=
  ((s.pos :: (s.pos+s.len) :: ls.flatMap edges).filter
    (fun x => s.pos ≤ x && x ≤ s.pos+s.len)).mergeSort

/-- For any pair of consecutive cuts actually chosen by the collector, reading at
    its start suffices to classify the entire interval, including file offsets. -/
theorem adjacent (ls : List LoadPages) (s : Span)
    (pieces : cuts ls s = pre ++ a :: b :: post)
    (aIn : s.pos ≤ a) (bIn : b ≤ s.pos+s.len) (lo : a ≤ y) (hi : y < b) :
    advance (y-a) (initialByte ls a) = initialByte ls y := by
  have sorted : (cuts ls s).Pairwise (· ≤ ·) := by
    unfold cuts
    simpa using List.pairwise_mergeSort (le := fun x y : Nat => decide (x ≤ y))
      (by intro x y z h k; simp at *; omega) (by intro x y; simp; omega) _
  rw [pieces, List.pairwise_append] at sorted
  apply affine ls lo
  intro e he
  constructor
  · exact (Nat.le_trans · lo)
  · intro ey
    by_cases ea : e ≤ a
    · exact ea
    have se : e ∈ cuts ls s := by
      simp [cuts,he,show s.pos ≤ e by omega,show e ≤ s.pos+s.len by omega]
    rw [pieces,List.mem_append, List.mem_cons, List.mem_cons] at se
    rcases se with p | rfl | rfl | q
    · have := sorted.2.2 e p a (by simp); omega
    · omega
    · omega
    · have right := (List.pairwise_cons.mp (List.pairwise_cons.mp sorted.2.1).2).1 e q
      omega

end EffectiveCell
#print axioms EffectiveCell.adjacent

namespace EffectiveCell

theorem zipped {xs : List α} (inside : (a,b) ∈ xs.zip (xs.drop 1)) :
    ∃ before after, xs = before ++ a :: b :: after := by
  induction xs with
  | nil => simp at inside
  | cons x xs ih =>
    cases xs with
    | nil => simp at inside
    | cons y ys =>
      change (a,b) ∈ (x,y) :: (y::ys).zip ys at inside
      rcases List.mem_cons.mp inside with eq | later
      · cases eq; exact ⟨[],ys,rfl⟩
      · obtain ⟨pre,post,h⟩ := ih later
        exact ⟨x::pre,post,congrArg (x :: ·) h⟩

theorem members {ls : List LoadPages} {s : Span} {x : Nat} (inside : x ∈ cuts ls s) :
    s.pos ≤ x ∧ x ≤ s.pos+s.len := by
  simp only [cuts, List.mem_mergeSort, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at inside
  exact inside.2

theorem selected {ls : List LoadPages} {s : Span} (inside : (a,b) ∈ (cuts ls s).zip ((cuts ls s).drop 1))
    (lo : a ≤ y) (hi : y < b) :
    advance (y-a) (initialByte ls a) = initialByte ls y := by
  obtain ⟨pre,post,h⟩ := zipped inside
  have along (x : Nat) (m : x ∈ a :: b :: post) := members (ls := ls) (s := s)
    (show x ∈ cuts ls s by rw [h]; exact List.mem_append_right pre m)
  exact adjacent ls s h (along a (by simp)).1 (along b (by simp)).2 lo hi

theorem offsetFile {ls : List LoadPages} {s : Span} (inside : (a,b) ∈ (cuts ls s).zip ((cuts ls s).drop 1))
    (atStart : initialByte ls a = .file off) (lo : a ≤ y) (hi : y < b)
    (bounded : off+(b-a) ≤ Patchelf.Elf.Layout.roundUp size 4096) :
    initialOffset ls size y = .ok (if off+(y-a) < size then some (off+(y-a)) else none) := by
  unfold initialOffset
  rw [← selected inside lo hi, atStart]
  simp only [advance]
  split
  · rfl
  · have lt : off+(y-a) < Patchelf.Elf.Layout.roundUp size 4096 := by omega
    simp [need,lt]; rfl

theorem offsetZero {ls : List LoadPages} {s : Span} (inside : (a,b) ∈ (cuts ls s).zip ((cuts ls s).drop 1))
    (atStart : initialByte ls a = .zero) (lo : a ≤ y) (hi : y < b) :
    initialOffset ls size y = .ok none := by
  unfold initialOffset; rw [← selected inside lo hi,atStart]; rfl

theorem offsetMissing {ls : List LoadPages} {s : Span} (inside : (a,b) ∈ (cuts ls s).zip ((cuts ls s).drop 1))
    (atStart : initialByte ls a = .missing) (lo : a ≤ y) (hi : y < b) :
    initialOffset ls size y = .error "inaccessible i386 relocation memory" := by
  unfold initialOffset; rw [← selected inside lo hi,atStart]; rfl
end EffectiveCell

namespace EffectiveCell

private theorem crosses {a y : Nat} {xs : List Nat} (lo : a ≤ y) (has : ∃ z ∈ xs, y < z) :
    ∃ l h, (l,h) ∈ (a::xs).zip xs ∧ l ≤ y ∧ y < h := by
  induction xs generalizing a with
  | nil => simp at has
  | cons x xs ih =>
    by_cases first : y < x
    · exact ⟨a,x,List.mem_cons_self,lo,first⟩
    · obtain ⟨z,zs,yz⟩ := has
      have later : z ∈ xs := (List.mem_cons.mp zs).resolve_left (by omega)
      obtain ⟨l,h,p,xl,xh⟩ := ih (a:=x) (by omega) ⟨z,later,yz⟩
      exact ⟨l,h,List.mem_cons_of_mem _ p,xl,xh⟩

theorem covers (ls : List LoadPages) (s : Span) (lo : s.pos ≤ y) (hi : y < s.pos+s.len) :
    ∃ a b, (a,b) ∈ (cuts ls s).zip ((cuts ls s).drop 1) ∧ a ≤ y ∧ y < b := by
  have start : s.pos ∈ cuts ls s := by simp [cuts]
  have stop : s.pos+s.len ∈ cuts ls s := by simp [cuts]
  have sorted : (cuts ls s).Pairwise (· ≤ ·) := by
    unfold cuts
    simpa using List.pairwise_mergeSort (le := fun x y : Nat => decide (x ≤ y))
      (by intro x y z h k; simp at *; omega) (by intro x y; simp; omega) _
  cases h : cuts ls s with
  | nil => simp [h] at start
  | cons a xs =>
    rw [h] at start stop sorted
    have aLo : a ≤ s.pos := by
      rcases List.mem_cons.mp start with head | tail
      · omega
      · exact (List.pairwise_cons.mp sorted).1 _ tail
    have later := (List.mem_cons.mp stop).resolve_left (by omega)
    exact crosses (Nat.le_trans aLo lo) ⟨_,later,hi⟩
end EffectiveCell
#print axioms EffectiveCell.covers

namespace EffectiveCell

theorem fileFailure {ls : List LoadPages} {s : Span}
    (inside : (a,b) ∈ (cuts ls s).zip ((cuts ls s).drop 1)) (span : a < b)
    (atStart : initialByte ls a = .file off)
    (past : Patchelf.Elf.Layout.roundUp size 4096 < off+(b-a)) :
    initialOffset ls size (b-1) = .error "i386 mapping extends past its backing file" := by
  unfold initialOffset
  rw [← selected inside (show a ≤ b-1 by omega) (show b-1 < b by omega), atStart]
  simp only [advance]
  have limit : size ≤ Patchelf.Elf.Layout.roundUp size 4096 := by simp [Patchelf.Elf.Layout.roundUp]; omega
  have file : ¬off+(b-1-a) < size := by omega
  have page : ¬off+(b-1-a) < Patchelf.Elf.Layout.roundUp size 4096 := by omega
  simp [file,need,page]; rfl
end EffectiveCell
#print axioms EffectiveCell.fileFailure
