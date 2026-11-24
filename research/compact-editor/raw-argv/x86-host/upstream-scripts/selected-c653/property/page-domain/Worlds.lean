import Mapped
namespace Editor.Header
private theorem finer (a b q n : Nat) (h : a/(q*n) < b/(q*n)) : a/q < b/q := by
  apply Nat.lt_of_not_ge
  intro le
  have coarse : (b/q)/n ≤ (a/q)/n := Nat.div_le_div_right le
  rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul] at coarse
  omega
private theorem hasCoarse (ps : Array Entry) {page q : Nat} (p : pageSizes.reverse.find? (compatible ps) = some page)
    (inWorld : q ∈ pageSizes) (c : compatible ps q = true) : q ∣ page := by
  have value : page ∈ pageSizes.reverse := List.mem_of_find?_eq_some p
  simp [pageSizes] at value inWorld
  rcases value with h|h|h|h|h <;> rcases inWorld with v|v|v|v|v <;> subst_vars <;>
      first | decide | simp [pageSizes,List.find?,c] at p <;> grind
theorem formerPages (pre later : Array Entry) (owner : Entry) (d len page : Nat)
    (pp : pageSizes.reverse.find? (compatible (pre.push owner ++ later)) = some page)
    (positive : 0 < len) (load : owner.kind = 1) (readable : owner.info &&& 4 != 0)
    (file : d+len ≤ owner.file.len) (memory : owner.file.len ≤ owner.extent)
    (isolated : ∀ p ∈ later, p.kind = 1 → 0 < p.extent →
        (p.va+p.extent-1)/page < (owner.va+d)/page ∨ (owner.va+d+len-1)/page < p.va/page) :
    pageSizes.all (fun q => !compatible (pre.push owner ++ later) q ||
      filePagesWith (pre.push owner ++ later) q (fun flags => flags &&& 4 != 0)
        (owner.file.pos+d) (owner.va+d) len) = true := by
  apply List.all_eq_true.mpr
  intro q hq
  by_cases c : compatible (pre.push owner ++ later) q = true
  · simp only [c,Bool.not_true,Bool.false_or]
    have hp : 0 < q := by simp [pageSizes] at hq; rcases hq with h|h|h|h|h <;> omega
    have own := Array.all_eq_true_iff_forall_mem.mp c owner (by simp)
    have rem : owner.file.pos%q = owner.va%q := by
      have pos : owner.extent ≠ 0 := by omega
      simp [load,pos] at own
      exact own.symm
    apply filePagesWith_insert pre later owner q d len _ hp positive load readable file memory rem
    intro p member kind extent
    obtain ⟨n, rfl⟩ := hasCoarse _ pp hq c
    rcases isolated p member kind extent with left|right
    · exact .inl (finer _ _ _ _ left)
    · exact .inr (finer _ _ _ _ right)
  · simp [Bool.eq_false_iff.mpr c]
end Editor.Header
