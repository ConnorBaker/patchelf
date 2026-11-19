import SourceStage
namespace Patchelf.Research.SourceStage
open Elf ClassView ClassWrites ProductionInsertion

def phQuery (v : View) (i : Nat) (k : Slot) := v.format.program.locate k (v.phBase i)

def loadFields (v : View) (src : ByteArray) (p : PathPlacement) (i : Nat) (k : Slot) : Nat :=
  if i = p.load ∧ (k = .fileSize ∨ k = .memorySize) then p.loadSize
  else v.format.field src v.format.program (v.phBase i) k

def phExtent (v : View) : Span := ⟨v.pht.pos,v.segments.size*v.format.program.size⟩

private theorem slotBounds (s : Schema) (k : Slot) (base : Nat) :
    let span := s.locate k base
    base ≤ span.pos ∧ span.pos+span.len ≤ base+s.size := by
  induction s generalizing base with
  | nil => simp [Schema.locate,Schema.size]
  | cons r tail ih =>
    rcases r with ⟨label,w⟩
    by_cases hit : label = k
    · simp [Schema.locate,Schema.size,hit]
    · have ends := ih (base+w)
      simp [Schema.locate,hit,Schema.size] at *; omega

private theorem within_ph (v : View) (i : Fin v.segments.size) (k : Slot) :
    (phExtent v).pos ≤ (phQuery v i k).pos ∧
    (phQuery v i k).pos+(phQuery v i k).len ≤ (phExtent v).pos+(phExtent v).len := by
  have row := slotBounds v.format.program k (v.phBase i)
  have room := Nat.mul_le_mul_right v.format.program.size (show i.val+1 ≤ v.segments.size from i.isLt)
  simp only [Nat.add_mul,Nat.one_mul] at room
  unfold View.phBase at row
  unfold phQuery View.phBase phExtent
  simp only; omega

private theorem sameRow (s : Schema) (k q : Slot) (base : Nat) (different : k ≠ q) :
    Apart (s.locate k base) (s.locate q base) := by
  induction s generalizing base with
  | nil => simp [Schema.locate,Apart]
  | cons x tail ih =>
    rcases x with ⟨label,width⟩
    by_cases a : label = k
    · subst label
      simp [Schema.locate,different,Apart]
      exact Or.inl (slotBounds tail q (base+width)).1
    · by_cases b : label = q
      · subst label
        simp [Schema.locate,a,Apart]
        exact Or.inr (slotBounds tail k (base+width)).1
      · simpa [Schema.locate,a,b] using ih (base+width)

private theorem other (v : View) (i j : Nat) (k q : Slot) (diff : i ≠ j ∨ k ≠ q) :
    Apart (phQuery v i k) (phQuery v j q) := by
  by_cases eq : i = j
  · subst i; exact sameRow _ _ _ _ (by simp_all)
  · have a := slotBounds v.format.program k (v.phBase i)
    have b := slotBounds v.format.program q (v.phBase j)
    unfold Apart phQuery
    unfold View.phBase at *
    rcases Nat.lt_or_gt_of_ne eq with lo|hi
    · have n := Nat.mul_le_mul_right v.format.program.size lo
      simp only [Nat.succ_eq_add_one,Nat.add_mul,Nat.one_mul] at n; omega
    · have n := Nat.mul_le_mul_right v.format.program.size hi
      simp only [Nat.succ_eq_add_one,Nat.add_mul,Nat.one_mul] at n; omega

def externalEdits (v : View) (p : PathPlacement) :=
  (p.assignments v).take 3 ++ (p.assignments v).drop 5

private theorem noEq (a q : Span) (nz : 0 < a.len) (dis : Apart a q) :
    ¬ (a.pos = q.pos ∧ a.len = q.len) := by unfold Apart at dis; omega

private theorem phEq (v : View) (i j : Nat) (a k : Slot) (nz : 0 < (phQuery v i a).len) :
    ((phQuery v i a).pos = (phQuery v j k).pos ∧ (phQuery v i a).len = (phQuery v j k).len)
      ↔ i = j ∧ a = k := by
  constructor
  · intro both
    by_cases e : i = j ∧ a = k
    · exact e
    · exact False.elim (noEq _ _ nz (other _ _ _ _ _ (by by_cases h : i=j <;> simp_all)) both)
  · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩

private def roll (q : Span) (acc : Nat) (e : Assignment) :=
  if e.span.pos = q.pos ∧ e.span.len = q.len then e.value else acc

private theorem unchanged_fold (q : Span) (xs : List Assignment) (acc : Nat)
    (h : ∀ e ∈ xs, 0 < e.span.len ∧ Apart e.span q) : xs.foldl (roll q) acc = acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨nz,clear⟩ := h e (by simp)
    simp only [List.foldl_cons,roll,if_neg (noEq _ _ nz clear)]
    exact ih acc (fun e he => h e (by simp [he]))

/-- Derived from source file extents and requested sizes. There is no need
    to inspect the future PHT or to supply its predicted field equalities. -/
theorem planned_program (v : View) (src : ByteArray) (p : PathPlacement)
    (fit : ∀ a ∈ p.assignments v, Fits a.schema a.base src.size a.slot a.value)
    (outside : ∀ e ∈ externalEdits v p, Apart e.span (phExtent v)) (i : Fin v.segments.size) (k : Slot) :
    let q := phQuery v i k
    (∀ a ∈ p.assignments v, compatible a q) ∧
      readEdits src v.format (p.assignments v) q = loadFields v src p i k := by
  intro q
  let first := (p.assignments v).take 3
  let last := (p.assignments v).drop 5
  let size := fun sl : Slot => Assignment.mk v.format.program (v.phBase p.load) sl p.loadSize
  have schedule : p.assignments v = first ++ [size .fileSize,size .memorySize] ++ last := rfl
  have extEq : externalEdits v p = first ++ last := rfl
  have hq := within_ph v i k
  have sep : ∀ e ∈ first ++ last, 0 < e.span.len ∧ Apart e.span q := by
    intro e he
    have belongs : e ∈ p.assignments v := by
      rw [schedule]; simp only [List.mem_append] at he ⊢; exact he.elim (fun x => Or.inl (Or.inl x)) Or.inr
    have apart := outside e (extEq ▸ he)
    refine ⟨(fit e belongs).1,?_⟩
    change Apart e.span (phQuery v i k)
    unfold Apart at *
    omega
  have sizes (sl : Slot) (mem : sl = .fileSize ∨ sl = .memorySize) :
      compatible (size sl) q ∧
      ((size sl).span.pos = q.pos ∧ (size sl).span.len = q.len ↔ p.load = i.val ∧ sl = k) := by
    have occurs : size sl ∈ p.assignments v := by
      rw [schedule]; rcases mem with rfl | rfl <;> simp
    have pos := (fit _ occurs).1
    refine ⟨?_,phEq _ _ _ _ _ pos⟩
    by_cases e : p.load = i.val ∧ sl = k
    · exact Or.inl (by change phQuery v p.load sl = phQuery v i k; rw [e.1,e.2])
    · exact Or.inr (other v p.load i sl k (by by_cases h : p.load=i.val <;> simp_all))
  obtain ⟨files,fy⟩ := sizes .fileSize (Or.inl rfl)
  obtain ⟨mems,my⟩ := sizes .memorySize (Or.inr rfl)
  constructor
  · intro e h
    rw [schedule] at h
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with (h | (rfl|rfl)) | h
    · exact Or.inr (sep e (List.mem_append_left _ h)).2
    · exact files
    · exact mems
    · exact Or.inr (sep e (List.mem_append_right _ h)).2
  · rw [schedule]
    change (first ++ [size .fileSize,size .memorySize] ++ last).foldl (roll q) _ = _
    rw [List.foldl_append,unchanged_fold _ _ _ (fun e he => sep e (List.mem_append_right _ he)),
      List.foldl_append,unchanged_fold _ _ _ (fun e he => sep e (List.mem_append_left _ he))]
    simp only [List.foldl_cons,List.foldl_nil,roll,fy,my,loadFields]
    by_cases own : p.load = i.val <;> by_cases a : k = .fileSize <;>
      by_cases b : k = .memorySize <;> simp_all [size,q,phQuery,Format.field] <;> grind
