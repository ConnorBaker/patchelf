import OriginalPlacement
namespace OriginalPlacement
open Patchelf.Elf ClassView MappedPathSet

/-- The original role byte is retained wherever the candidate writes it. -/
def Compatible (reads : Reads) (payload : ByteArray) (addr : Nat) : Prop :=
  ∀ p ∈ reads, addr ≤ p.1 → ∀ b, payload[p.1-addr]? = some b → b = p.2

private def fits (reads : Reads) (payload : ByteArray) (addr : Nat) :=
  reads.all fun (pos,b) => pos < addr || (payload[pos-addr]?).all (· == b)

private theorem fits_iff : fits reads payload addr = true ↔ Compatible reads payload addr := by
  simp only [fits, Compatible, Array.all_eq_true_iff_forall_mem, Bool.or_eq_true, decide_eq_true_eq,
    Option.all_eq_true, beq_iff_eq]
  constructor
  · intro h p hp le
    rcases h p hp with lt | eq
    · omega
    · exact eq
  · intro h p hp
    by_cases lt : p.1 < addr
    · exact Or.inl lt
    · exact Or.inr (h p hp (by omega))

private abbrev State := MProd (Option Nat) PUnit

private theorem firstHit {sz k : Nat} (room : k < sz) (blank done : State)
    (step : Nat → State → Except String (ForInStep State))
    (miss : ∀ i < k, step i blank = .ok (.yield blank))
    (hit : step k blank = .ok (.done done)) :
    forIn [:sz] blank step = .ok done := by
  have scan (n i : Nat) (endpt : i+n=sz) (left : i≤k) :
      forIn (List.range' i n) blank step = .ok done := by
    induction n generalizing i with
    | zero => omega
    | succ n ih =>
      rw [List.range'_succ,List.forIn_cons]
      by_cases stop : i=k
      · subst i; rw [hit]; rfl
      · rw [miss i (by omega)]
        exact ih (i+1) (by omega) (by omega)
  simpa [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size] using scan sz 0 (Nat.zero_add sz) (Nat.zero_le _)

/-- The first compatible aligned start after a mismatching default is selected.
    The acquisition reads only the original source, payload and selected LOAD resources. -/
theorem leastFromOriginal {src : ByteArray} {s : PathNameSource} {cut endVA alignment : Nat}
    {payload : ByteArray} {first last k : Nat} {reads : Reads}
    (original : acquire src s cut endVA alignment payload = .ok (first,last,reads))
    (room : k < (last-first)/alignment+1) (later : first+k*alignment ≠ first)
    (earlier : ∀ i < k, ¬Compatible reads payload (first+i*alignment))
    (accept : Compatible reads payload (first+k*alignment)) :
    versionPoolAddress src s cut endVA alignment payload = .ok (first+k*alignment) := by
  rw [split,original]
  change choose first last alignment payload reads = _
  unfold choose
  let blank : State := ⟨none,()⟩
  let done : State := ⟨some (first+k*alignment),()⟩
  have run (loop : Nat → State → Except String (ForInStep State))
      (miss : ∀ i < k, loop i blank = .ok (.yield blank))
      (hit : loop k blank = .ok (.done done)) :
      forIn [:(last-first)/alignment+1] blank loop = .ok done :=
    firstHit room blank done loop miss hit
  rw [run]
  · rfl
  · intro j bound
    have no : fits reads payload (first+j*alignment)=false :=
      Bool.eq_false_iff.mpr (fun h => earlier j bound (fits_iff.mp h))
    simp only [fits] at no
    simp only [no,Bool.false_eq_true,ite_false]
    rfl
  · have yes := fits_iff.mpr accept
    simp only [fits] at yes
    simp only [yes,ite_true,need,bne_iff_ne,if_pos later]
    rfl

private theorem leastWitness {P : Nat → Prop} {n : Nat} (yes : P n) :
    ∃ k ≤ n, P k ∧ ∀ i < k, ¬P i := by
  classical
  let test := fun i => decide (P i)
  have h := List.findIdx_lt_length_of_exists (xs := List.range (n+1)) (p := test)
    ⟨n,by simp,by simpa [test] using yes⟩
  obtain ⟨ok,before⟩ := (List.findIdx_eq h).mp rfl
  exact ⟨(List.range (n+1)).findIdx test,Nat.le_of_lt_succ (by simpa using h),by simpa [test] using ok,by simpa [test] using before⟩

theorem existsFromOriginal {src : ByteArray} {s : PathNameSource} {cut endVA alignment : Nat}
    {payload : ByteArray} {first last : Nat} {reads : Reads}
    (original : acquire src s cut endVA alignment payload = .ok (first,last,reads))
    (positive : 0 < alignment) (occupied : ¬Compatible reads payload first)
    (room : ∃ k < (last-first)/alignment+1, Compatible reads payload (first+k*alignment)) :
    ∃ k < (last-first)/alignment+1, Compatible reads payload (first+k*alignment) ∧
      (∀ j < k, ¬Compatible reads payload (first+j*alignment)) ∧
      versionPoolAddress src s cut endVA alignment payload = .ok (first+k*alignment) := by
  obtain ⟨n,hn,valid⟩ := room
  obtain ⟨k,le,matchAt,earlier⟩ := leastWitness (P := fun i => Compatible reads payload (first+i*alignment)) valid
  have bound := Nat.lt_of_le_of_lt le hn
  have later : first+k*alignment ≠ first := by
    have nz : k ≠ 0 := by
      rintro rfl
      exact occupied (by simpa using matchAt)
    have hpos := Nat.mul_pos (Nat.zero_lt_of_ne_zero nz) positive
    omega
  exact ⟨k,bound,matchAt,earlier,leastFromOriginal original bound later earlier matchAt⟩

#print axioms existsFromOriginal
#print axioms leastFromOriginal
end OriginalPlacement
