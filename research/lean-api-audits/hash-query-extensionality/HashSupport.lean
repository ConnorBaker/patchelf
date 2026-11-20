import Hash

namespace ElfDenotation.SymbolHash

/-- Exact control-flow outcome for a name absent from every in-bounds slot.
It may still be a traversal error. -/
private theorem pointer_miss (count : Nat) (next : Nat → Nat) (test : Nat → Bool)
    (miss : ∀ i < count, test i = false) (fuel start : Nat) :
    pointerWalk count next test fuel start = pointerWalk count next (fun _ => false) fuel start := by
  induction fuel generalizing start with
  | zero => rfl
  | succ fuel ih =>
    by_cases z : start = 0
    · simp [pointerWalk,z]
    by_cases b : start < count <;> simp [pointerWalk,z,b,miss,ih]

private theorem gnu_miss (t : GNU) (names : Nat → Name) (eligible : Nat → Bool)
    (q : Name) (hash : UInt32) (miss : ∀ i < t.count, names i ≠ q) (fuel start : Nat) :
    gnuWalk t names eligible q hash fuel start =
      gnuWalk t (fun _ => []) (fun _ => false) [] 0 fuel start := by
  induction fuel generalizing start with
  | zero => rfl
  | succ fuel ih =>
    by_cases b : t.first ≤ start && start < t.count
    · have n := miss start (by simpa using ((by simpa using b : t.first ≤ start ∧ start < t.count)).2)
      simp [gnuWalk,b,n,ih]
    · simp [gnuWalk,b]

/-- Without a structural certificate, an absent name preserves the exact error or miss
of the same lookup with no eligible symbols. -/
theorem SysV.miss_unchecked (t : SysV) (names : Nat → Name) (eligible : Nat → Bool) (q : Name)
    (absent : ∀ i < t.count, names i ≠ q) :
    t.lookup names eligible q = t.lookup names (fun _ => false) q := by
  unfold SysV.lookup
  split
  · rfl
  · simp only [Bool.and_false]
    apply pointer_miss
    intro i hi
    simp [absent i hi]

theorem GNU.miss_unchecked (t : GNU) (names : Nat → Name) (eligible : Nat → Bool) (q : Name)
    (absent : ∀ i < t.count, names i ≠ q) :
    t.lookup names eligible q = t.lookup names (fun _ => false) q := by
  unfold GNU.lookup
  dsimp only
  repeat' first | split | rfl
  exact (gnu_miss _ _ _ _ _ absent _ _).trans (gnu_miss _ _ _ _ _ absent _ _).symm

/-- All buckets terminate independently of the labels and eligibility of their slots.
This permits false negatives from bloom words and unreachable symbol declarations. -/
def SysV.bucketMisses (t : SysV) : Bool :=
  t.buckets != 0 && (List.range t.buckets).all fun b =>
    decide (pointerWalk t.count t.chain (fun _ => false) t.count (t.bucket b) = .ok [])

def GNU.bucketMisses (t : GNU) : Bool :=
  t.buckets != 0 && t.bloomWords != 0 && (List.range t.buckets).all fun b =>
    t.bucket b == 0 || decide (gnuWalk t (fun _ => []) (fun _ => false) [] 0 t.count (t.bucket b) = .ok [])

theorem SysV.miss (t : SysV) (names : Nat → Name) (eligible : Nat → Bool) (q : Name)
    (absent : ∀ i < t.count, names i ≠ q) (valid : t.bucketMisses) :
    t.lookup names eligible q = .ok [] := by
  simp only [bucketMisses,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,List.mem_range,decide_eq_true_eq] at valid
  rw [SysV.lookup, ite_eq_right valid.1, pointer_miss]
  · exact valid.2 _ (Nat.mod_lt _ (Nat.pos_of_ne_zero valid.1))
  · intro i hi
    simp [absent i hi]

theorem GNU.miss (t : GNU) (names : Nat → Name) (eligible : Nat → Bool) (q : Name)
    (absent : ∀ i < t.count, names i ≠ q) (valid : t.bucketMisses) :
    t.lookup names eligible q = .ok [] := by
  simp only [bucketMisses,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,List.mem_range,
    Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at valid
  obtain ⟨⟨b,w⟩,walks⟩ := valid
  simp only [GNU.lookup,b,w,decide_false,Bool.false_or,Bool.false_eq_true,↓reduceIte]
  split
  · rfl
  · obtain z | walk := walks ((gnuHash q).toNat % t.buckets) (Nat.mod_lt _ (Nat.pos_of_ne_zero b))
    · simp [z]
    · split
      · rfl
      · exact (gnu_miss _ _ _ _ _ absent _ _).trans walk

/-- Compare the actual ordered lookup results, including duplicate names and their ordinals. -/
def agreeOnNames (xs ys : List Name) (left right : Name → Check (List Nat)) : Bool :=
  (xs ++ ys).all fun q => decide (left q = right q)

theorem agreeOnNames_iff (xs ys : List Name) (left right : Name → Check (List Nat))
    (lm : ∀ q ∉ xs, left q = .ok []) (rm : ∀ q ∉ ys, right q = .ok []) :
    agreeOnNames xs ys left right ↔ ∀ q, left q = right q := by
  simp only [agreeOnNames,List.all_eq_true,decide_eq_true_eq,List.mem_append]
  constructor
  · intro tested q
    by_cases h : q ∈ xs ∨ q ∈ ys
    · exact tested q h
    · exact (lm q fun m => h (.inl m)).trans (rm q fun m => h (.inr m)).symm
  · intro all q _
    exact all q
end ElfDenotation.SymbolHash
