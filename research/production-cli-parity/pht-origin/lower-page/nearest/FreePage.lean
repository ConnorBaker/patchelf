import Patchelf.Elf.StackPlacement
import Init.Data.List.Sort.Lemmas

namespace Patchelf.Elf.ClassView.HeaderPage

private def step (p top : Nat) (c : Span) : Nat :=
  if c.overlaps ⟨top-p,p⟩ then c.pos / p * p else top

private theorem floor_bound {p n x : Nat} (pos : 0 < p) (aligned : p ∣ n) (bound : n ≤ x) :
    n ≤ x / p * p := by
  obtain ⟨k,h⟩ := aligned
  rw [Nat.mul_comm] at h
  rw [h] at bound ⊢
  exact Nat.mul_le_mul_right p ((Nat.le_div_iff_mul_le pos).2 bound)

private theorem preserves_candidate (p lo : Nat) (hp : 0 < p) (aligned : p ∣ lo)
    (xs : List Span) (top : Nat) (bound : lo+p ≤ top)
    (free : ∀ c ∈ xs, c.overlaps ⟨lo,p⟩ = false) :
    lo+p ≤ xs.foldl (step p) top := by
  induction xs generalizing top with
  | nil => exact bound
  | cons c xs ih =>
    apply ih (step p top c) _ (fun d hd => free d (by simp [hd]))
    unfold step
    split
    · rename_i hit
      have miss := free c (by simp)
      simp [Span.overlaps] at hit miss
      exact floor_bound hp (Nat.dvd_add aligned (Nat.dvd_refl p)) (by omega)
    · exact bound

/-- A page-size interval lies above the reserved lower bound, ends at or
below the image base, and misses every elected span. -/
def Available (base page : Nat) (claims : Array Span) (low : Nat) : Prop :=
  65536 ≤ low ∧ page ∣ low ∧ low + page ≤ base ∧
    ∀ c ∈ claims, c.overlaps ⟨low,page⟩ = false

private theorem step_le (p top : Nat) (c : Span) : step p top c ≤ top := by
  unfold step
  split
  · rename_i hit
    simp [Span.overlaps] at hit
    by_cases h : p ≤ top
    · exact Nat.le_trans (Nat.div_mul_le_self ..) (by omega)
    · have small : c.pos < p := by omega
      simp [Nat.div_eq_of_lt small]
  · exact Nat.le_refl _

private theorem sound_scan (p : Nat) (xs : List Span) (order : xs.Pairwise (fun a b => b.pos ≤ a.pos))
    (top : Nat) (ht : p ∣ top) :
    let res := xs.foldl (step p) top
    res ≤ top ∧ p ∣ res ∧
      (p ≤ res → ∀ c ∈ xs, c.overlaps ⟨res-p,p⟩ = false) ∧
      (res = top ∨ ∃ c ∈ xs, res ≤ c.pos) := by
  induction xs generalizing top with
  | nil => simp_all
  | cons c xs ih =>
    have ⟨later,tail⟩ := List.pairwise_cons.mp order
    have al : p ∣ step p top c := by
      unfold step; split
      · exact Nat.dvd_mul_left ..
      · exact ht
    obtain ⟨ub,alg,holes,atEnd⟩ := ih tail _ al
    let res := xs.foldl (step p) (step p top c)
    have end_or_safe : (res = top ∧ c.overlaps ⟨top-p,p⟩ = false) ∨ res ≤ c.pos := by
      rcases atEnd with same | ⟨d,hd,le⟩
      · change res = step p top c at same
        unfold step at same
        split at same
        · exact Or.inr (same ▸ Nat.div_mul_le_self ..)
        · rename_i miss
          exact Or.inl ⟨same,by simpa using miss⟩
      · exact Or.inr (Nat.le_trans le (later d hd))
    change res ≤ top ∧ p ∣ res ∧ _ ∧ _
    refine ⟨Nat.le_trans ub (step_le ..),alg,?_,?_⟩
    · intro enough x hx
      change p ≤ res at enough
      change x.overlaps ⟨res-p,p⟩ = false
      rcases List.mem_cons.mp hx with eq | rest
      · subst x
        rcases end_or_safe with ⟨same,miss⟩ | h
        · simpa [same] using miss
        · simp [Span.overlaps]; omega
      · exact holes enough x rest
    · exact end_or_safe.imp And.left fun h => ⟨c, List.mem_cons_self, h⟩

/-- Every successful answer is feasible, including on an initially
unqualified image. Failure therefore characterizes exhaustion of the
admissible pages for a positive page size and aligned base. -/
theorem returned_available (actual : freeHeaderPage? base page claims = some low) :
    Available base page claims low := by
  let sorted := claims.toList.mergeSort (fun left right => decide (right.pos ≤ left.pos))
  let top := sorted.foldl (step page) base
  change (do
      guard (page != 0 && base % page == 0)
      guard (65536 + page ≤ top)
      return top-page) = some low at actual
  by_cases hp : page = 0
  · simp [hp,guard, failure] at actual
  by_cases hb : base % page = 0
  · by_cases bound : 65536 + page ≤ top
    · simp [hp,hb,bound,guard] at actual
      subst low
      have h := List.pairwise_mergeSort (le := fun a b : Span => decide (b.pos ≤ a.pos))
        (by intro a b c; simp; omega) (by intro a b; simp; omega) claims.toList
      have order : sorted.Pairwise (fun a b => b.pos ≤ a.pos) := by simpa [sorted] using h
      obtain ⟨ub,al,free,_⟩ := sound_scan page sorted order base (Nat.dvd_of_mod_eq_zero hb)
      change top ≤ base at ub
      change page ∣ top at al
      exact ⟨by omega, Nat.dvd_sub al (Nat.dvd_refl _), by omega,
        fun c hc => free (by change page ≤ top; omega) c (by simpa [sorted] using hc)⟩
    · simp [guard,hp,hb,bound, failure] at actual
  · simp [guard,hp,hb, failure] at actual

/-- One original free page suffices for the actual selector to return the
highest free page. The witness involves only the original address ranges. -/
theorem useful_greatest (hp : 0 < page) (hb : page ∣ base)
    (available : Available base page claims witness) :
    ∃ result, freeHeaderPage? base page claims = some result ∧
      Available base page claims result ∧
      ∀ other, Available base page claims other → other ≤ result := by
  let sorted := claims.toList.mergeSort (fun left right => decide (right.pos ≤ left.pos))
  let top := sorted.foldl (step page) base
  have bound (x : Nat) (ok : Available base page claims x) : x+page ≤ top :=
    preserves_candidate page x hp ok.2.1 sorted base ok.2.2.1
      (fun c hc => ok.2.2.2 c (by simpa [sorted] using hc))
  have above : 65536 + page ≤ top := by
    have := bound witness available
    have := available.1
    omega
  have actual : freeHeaderPage? base page claims = some (top-page) := by
    unfold freeHeaderPage?
    change (do
      guard (page != 0 && base % page == 0)
      guard (65536 + page ≤ top)
      return top-page) = some (top-page)
    simp [Nat.ne_of_gt hp,Nat.mod_eq_zero_of_dvd hb,above,guard]
  exact ⟨_,actual,returned_available actual, fun y hy => by have := bound y hy; omega⟩

theorem none_iff (hp : 0 < page) (hb : page ∣ base) :
    freeHeaderPage? base page claims = none ↔ ¬ ∃ low, Available base page claims low := by
  constructor
  · rintro hn ⟨lo,h⟩
    obtain ⟨_,got,_⟩ := useful_greatest hp hb h
    rw [hn] at got; contradiction
  · intro empty
    cases h : freeHeaderPage? base page claims with
    | none => rfl
    | some low => exact False.elim (empty ⟨low, returned_available h⟩)

#print axioms useful_greatest
#print axioms returned_available
#print axioms none_iff
end Patchelf.Elf.ClassView.HeaderPage
