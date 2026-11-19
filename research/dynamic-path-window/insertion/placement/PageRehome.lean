import GlibcPHTObserver

namespace ElfDenotation.PageRehome

/-- For backward extension of a segment, a page-aligned protection boundary is
retained exactly when the extension fits before the old start within that page. -/
theorem same_start_iff (pagePositive : 0 < page) (room : amount ≤ start) :
    GlibcPHTObserver.down page (start-amount) = GlibcPHTObserver.down page start ↔
      amount ≤ start % page := by
  unfold GlibcPHTObserver.down
  rw [Nat.mul_left_inj (Nat.ne_of_gt pagePositive), Nat.div_eq_iff pagePositive]
  have divided := Nat.mod_add_div start page
  rw [Nat.mul_comm page] at divided
  have remainder := Nat.mod_lt start pagePositive
  omega

/-- Extending the start and size by the same amount keeps the exclusive upper boundary. -/
theorem same_stop (room : amount ≤ start) :
    GlibcPHTObserver.down page (start-amount+(size+amount)) =
      GlibcPHTObserver.down page (start+size) := by
  congr 1
  omega

/-- A new table of `width` bytes can consume a verified interval beginning at
`start` and continuing for `inside` available bytes. Any additional bytes
come from an available interval immediately before `start`. -/
def accepts (pages : List Nat) (start inside preceding width extension : Nat) : Prop :=
  extension ≤ start ∧ extension ≤ preceding ∧ width ≤ extension + inside ∧
  ∀ p ∈ pages, GlibcPHTObserver.down p (start-extension) = GlibcPHTObserver.down p start

/-- Eliminate the placement choice: the least required extension works whenever
any extension in this contiguous interval family preserves the elected boundaries. -/
theorem least_extension (positive : ∀ p ∈ pages, 0 < p) :
    (∃ e, accepts pages start inside preceding width e) ↔
      accepts pages start inside preceding width (width-inside) := by
  constructor
  · rintro ⟨e, room, available, space, pagesKept⟩
    have least : width-inside ≤ e := by omega
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro p member
    apply (same_start_iff (positive p member) (by omega)).2
    exact least.trans ((same_start_iff (positive p member) room).1 (pagesKept p member))
  · exact fun works => ⟨_,works⟩

/-- An executable source resource check for precisely this placement family. -/
def feasible (pages : List Nat) (start inside preceding width : Nat) : Bool :=
  let extra := width - inside
  decide (extra ≤ start ∧ extra ≤ preceding) && pages.all fun p => decide (extra ≤ start % p)

theorem feasible_iff (positive : ∀ p ∈ pages, 0 < p) :
    feasible pages start inside preceding width = true ↔
      ∃ e, accepts pages start inside preceding width e := by
  rw [least_extension positive]
  simp only [feasible, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, accepts]
  constructor
  · rintro ⟨⟨room,available⟩,residues⟩
    exact ⟨room, available, by omega, fun p hp =>
      (same_start_iff (positive p hp) room).2 (residues p hp)⟩
  · rintro ⟨room,available,_,preserved⟩
    exact ⟨⟨room,available⟩, fun p hp =>
      ((same_start_iff (positive p hp) room).1 (preserved p hp))⟩

end ElfDenotation.PageRehome
