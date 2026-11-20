import LayoutPhases
namespace Patchelf.Elf.ResolutionCache.Phases

private theorem rankedLoop {α : Type} (step : Nat → Nat → α → Except String (ForInStep α))
    (n : Nat) (k i j l : Nat) (a : α)
    (rank : j = i - (if n < i then 1 else 0))
    (len : l = k - (if i ≤ n ∧ n < i+k then 1 else 0)) :
    forIn (List.range' i k) a (fun x s => if x = n then pure (.yield s)
      else step x (if x < n then x else x-1) s) =
    forIn (List.range' j l) a (fun y s => step (if y<n then y else y+1) y s) := by
  induction k generalizing i j l a with
  | zero => have : l = 0 := by omega
            simp [this]
  | succ k ih =>
    by_cases same : i = n
    · subst i
      simp only [List.range'_succ, List.forIn_cons]
      apply ih
      · split at rank <;> split <;> omega
      · split at len <;> split <;> omega
    · have nonempty : 0 < l := by split at len <;> omega
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
      have index : (if j<n then j else j+1) = i := by split at rank <;> split <;> omega
      have dest : (if i<n then i else i-1) = j := by split at rank <;> split <;> omega
      simp only [List.range'_succ,List.forIn_cons,if_neg same,index,dest]
      cases hb : step i j a with
      | error _ => rfl
      | ok r =>
        cases r with
        | done _ => rfl
        | yield s =>
          apply ih
          · split at rank <;> split <;> omega
          · split at len <;> split <;> omega
def rankedSectionRows (put : α → Nat → ByteArray → α) (e : ElfFile) (input : ByteArray)
    (note sh : Nat) (start : α) : Except String (α × Bool) := do
  let mut output := start
  let mut allowed := true
  for j in [:e.sections.size - (if note < e.sections.size then 1 else 0)] do
    let i := if j < note then j else j+1
    let row := input.extract (sh+i*64) (sh+(i+1)*64)
    let (ok,bytes) ← compactRow e input row note (sh+j*64)
    allowed := allowed && ok
    output := put output (sh+j*64) bytes
  return (output,allowed)

theorem rankedSectionRows_eq (put : α → Nat → ByteArray → α) (e : ElfFile)
    (input : ByteArray) (note sh : Nat) (start : α) :
    sectionRows put e input note sh start = rankedSectionRows put e input note sh start := by
  unfold sectionRows rankedSectionRows
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', pure_bind]
  simp only [beq_iff_eq, Std.Legacy.Range.size, Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one]
  let step (i j : Nat) (s : MProd Bool α) : Except String (ForInStep (MProd Bool α)) := do
    let (ok,bs) ← compactRow e input (input.extract (sh+i*64) (sh+(i+1)*64)) note (sh+j*64)
    return .yield ⟨s.fst && ok, put s.snd (sh+j*64) bs⟩
  congr 1
  apply rankedLoop step <;> simp

theorem rankedSectionRows_bind (put : α → Nat → ByteArray → α) (e : ElfFile)
    (src : ByteArray) (n sh : Nat) (x : α) (k : α × Bool → Except String β) :
    (sectionRows put e src n sh x >>= k) = (rankedSectionRows put e src n sh x >>= k) := by
  rw [rankedSectionRows_eq]
#print axioms rankedSectionRows_eq
end Patchelf.Elf.ResolutionCache.Phases
