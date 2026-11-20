import PackageVersionRemoval
namespace ElfDenotation.PackageVersions
open Growth Growth.FormatSpec ScalarDescriptionProbe RuntimeSymbolBindings LocalRoles NameOnly.RuntimeCore

def Covered (small large : List Range) : Prop :=
  ∀ a ∈ small, ∃ b ∈ large, b.1 ≤ a.1 ∧ a.1+a.2 ≤ b.1+b.2

theorem clear_mono (within : Covered small large) (old : clear spans large = true) :
    clear spans small = true := by
  apply List.all_eq_true.mpr
  intro t ht
  apply List.all_eq_true.mpr
  intro a ha
  obtain ⟨b,hb,lo,hi⟩ := within a ha
  have away := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp old t ht) b hb)
  apply decide_eq_true
  change t.1+t.2 ≤ b.1 ∨ b.1+b.2 ≤ t.1 at away
  change t.1+t.2 ≤ a.1 ∨ a.1+a.2 ≤ t.1
  omega

private theorem pair_mono {permit : SharedFormat.Versions.Window → α → List Range → Bool}
    (mono : ∀ o v, permit o v large = true → permit o v small = true)
    (before : pairPermits permit data large = true) : pairPermits permit data small = true := by
  cases data with
  | none => rfl
  | some p =>
    exact Bool.and_eq_true_iff.mpr ⟨mono _ _ (Bool.and_eq_true_iff.mp before).1,
      mono _ _ (Bool.and_eq_true_iff.mp before).2⟩

theorem safe_mono (within : Covered small large) (old : safe input data large = true) :
    safe input data small = true := by
  obtain ⟨⟨s,n⟩,d⟩ := (by simpa only [safe,Bool.and_eq_true] using old : (_ ∧ _) ∧ _)
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨clear_mono within s,
    pair_mono (fun _ _ => clear_mono within) n⟩,pair_mono (fun _ _ => clear_mono within) d⟩

theorem capture_filtered (file : Buffer) (s : Input) (keep : NameOnly.RuntimeCore.Dynamic → Bool)
    (preserve : ∀ row, row.1.val ∈ ([5,10,0x6ffffffe,0x6fffffff,0x6ffffffc,0x6ffffffd] : List Nat) →
      keep row = true) :
    captureAt file {s with rows := s.rows.filter keep} = captureAt file s := by
  have tag (n : Nat) (mem : n ∈ ([5,10,0x6ffffffe,0x6fffffff,0x6ffffffc,0x6ffffffd] : List Nat)) :
      selector (s.rows.filter keep) n = selector s.rows n := by
    unfold selector
    rw [List.filter_filter]
    have eq : (fun row : NameOnly.RuntimeCore.Dynamic => (row.1.val == n) && keep row) = (fun row => row.1.val == n) := by
      funext row
      by_cases h : row.1.val=n
      · simp [h,preserve row (h.symm ▸ mem)]
      · simp [h]
    simp [eq]
  unfold captureAt
  change (do readData file {s with rows := s.rows.filter keep} (← SectionVersions.readSections file s.order s.header)) = _
  cases h : SectionVersions.readSections file s.order s.header with
  | error e =>
    simp only [Bind.bind,Except.bind]

  | ok rs =>
    simp only [Bind.bind,Except.bind,readData,fromRows,Family.tags]
    simp only [tag 5 (by decide),tag 10 (by decide),tag 0x6ffffffe (by decide),tag 0x6fffffff (by decide),
      tag 0x6ffffffc (by decide),tag 0x6ffffffd (by decide)]
theorem capture_retained (file : Buffer) (s : Input) :
    captureAt file {s with rows := s.rows.filter RuntimeTrailingRemoval.retained} = captureAt file s := by
  apply capture_filtered
  intro row listed
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  unfold RuntimeTrailingRemoval.retained
  rcases listed with h|h|h|h|h|h <;> simp [h]

end ElfDenotation.PackageVersions
