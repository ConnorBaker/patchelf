
import Editor.Header
import Init.Data.Range.Lemmas
import Init.Data.Array.Find
namespace Editor.Header
private theorem findInserted {α} (before after : Array α) (a : α) (test : α → Bool)
    (yes : test a = true) (no : ∀ b ∈ after, ¬test b = true) :
    (before.push a ++ after).findRev? test = some a := by
  rw [Array.findRev?_eq_find?_reverse, Array.reverse_append, Array.find?_eq_some_iff_append]
  refine ⟨yes, after.reverse, before.reverse, ?_, ?_⟩
  · simp only [Array.push_eq_append, Array.reverse_append, show (#[a].reverse) = #[a] by rfl, Array.append_assoc]
  · simpa using no

private theorem yields {α β} (xs : List α) (b : β) (f : α → β → Id (ForInStep β))
    (ok : ∀ x ∈ xs, f x b = .yield b) : forIn xs b f = b := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons, ok x (by simp)]
    exact ih (fun y hy => ok y (by simp [hy]))

theorem filePagesWith_insert (before after : Array Entry) (seg : Entry) (page d len : Nat)
    (accept : Nat → Bool) (hp : 0 < page) (positive : 0 < len)
    (load : seg.kind = 1) (readable : accept seg.info = true)
    (file : d+len ≤ seg.file.len) (memory : seg.file.len ≤ seg.extent)
    (congruent : seg.file.pos%page = seg.va%page)
    (later : ∀ p ∈ after, p.kind = 1 → 0 < p.extent →
      (p.va+p.extent-1)/page < (seg.va+d)/page ∨ (seg.va+d+len-1)/page < p.va/page) :
    filePagesWith (before.push seg ++ after) page accept (seg.file.pos+d) (seg.va+d) len = true := by
  unfold filePagesWith
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  rw [yields]
  · rfl
  · intro i h
    simp [List.mem_range'_1, Std.Legacy.Range.size] at h
    have low := h.1
    have high : i ≤ (seg.va+d+len-1)/page := by omega
    let lo := max (seg.va+d) (i*page)
    let hi := min (seg.va+d+len) ((i+1)*page)
    have value : lo/page = i := by
      by_cases h : i*page ≤ seg.va+d
      · rw [show lo = seg.va+d from Nat.max_eq_left h]
        exact Nat.le_antisymm low ((Nat.le_div_iff_mul_le hp).2 h)
      · rw [show lo = i*page from Nat.max_eq_right (by omega), Nat.mul_div_cancel _ hp]
    have lower : seg.va/page ≤ i := Nat.le_trans (Nat.div_le_div_right (by omega : seg.va ≤ seg.va+d)) low
    have upper : i ≤ (seg.va+seg.extent-1)/page := Nat.le_trans high (Nat.div_le_div_right (by omega))
    have owner : (before.push seg ++ after).findRev? (fun p => p.kind == 1 && p.extent > 0 &&
        p.va/page ≤ lo/page && lo/page ≤ (p.va+p.extent-1)/page) = some seg := by
      apply findInserted
      · simp [load,show 0 < seg.extent by omega,value,lower,upper]
      · intro p h seen
        simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,value] at seen
        rcases seen with ⟨⟨⟨hk,hm⟩,hl⟩,hu⟩
        rcases later p h hk hm with left | right <;> omega
    have addr : seg.file.pos/page*page + (lo-seg.va/page*page) = seg.file.pos+d+(lo-(seg.va+d)) := by
      have h₁ := Nat.mod_add_div seg.file.pos page
      have h₂ := Nat.mod_add_div seg.va page
      rw [Nat.mul_comm] at h₁ h₂
      have : seg.va+d ≤ lo := Nat.le_max_left ..
      omega
    split
    · rename_i p seen
      have eq : p = seg := Option.some.inj (seen.symm.trans owner)
      subst p
      split
      · rfl
      · rename_i bad
        exfalso
        apply bad
        have finish : hi ≤ seg.va+seg.file.len := Nat.le_trans (Nat.min_le_left ..) (by omega)
        change (accept seg.info && (do
          guard (seg.file.len > 0 && seg.file.len ≤ seg.extent && (seg.file.len == seg.extent || hi ≤ seg.va+seg.file.len))
          pure (seg.file.pos/page*page + (lo - seg.va/page*page)) : Option Nat) == some _) = true
        simp [readable,show 0 < seg.file.len by omega,memory,finish,addr,guard,lo]
    · rename_i no
      exact False.elim (no seg owner)
end Editor.Header
#print axioms Editor.Header.filePagesWith_insert
