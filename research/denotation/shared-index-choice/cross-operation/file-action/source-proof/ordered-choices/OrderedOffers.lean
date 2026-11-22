module
public import Patchelf.Elf.StoredNeeded
import all Patchelf.Elf.StoredNeeded
@[expose] public section
open Patchelf.Elf StoredNeeded ClassView
namespace EnrolledFile

/-- The original spelling pair exists. A changed pair admits at least one
    original index with the required new spellings and retained byte reads. -/
def Feasible (src : ByteArray) (opts : List Names) (f : Format) (reads : List Span) (s : Site) : Prop :=
  ∃ old, decode f s (s.word.bytes src) = .ok old ∧
    (old = action opts old ∨ ∃ i ∈ s.codes, s.names i = some (action opts old).2 ∧ permits src reads f s i)

/-- Least original index shared by the two lookups and permitted by the enrolled reads. -/
theorem first_code (s : Site) (w : Names) (permit : Nat → Bool) (i : Nat) :
    s.choose w permit = some i ↔
      s.names i = some w ∧ permit i ∧ i ∈ s.codes ∧ ∀ j < i, s.names j = some w → permit j = false := by
  simp [Site.choose,Site.codes,List.find?_range_eq_some,and_assoc]; grind

theorem chosen_field (h : Claimed src opts f s a reads) (changed : a.1 ≠ action opts a.1) :
    let wanted := (action opts a.1).2
    let permit := permits src reads f s
    ∃ i, encode f s.word.len i = a.2 ∧ s.names i = some wanted ∧ permit i ∧
        i ∈ s.codes ∧ ∀ j < i, s.names j = some wanted → permit j = false := by
  obtain ⟨i,selected,bytes⟩ := Option.map_eq_some_iff.mp (by simpa only [representation,if_neg changed] using h.2)
  exact ⟨i,bytes,(first_code ..).mp selected⟩

theorem assign_of_feasible (haveCodes : ∀ s ∈ sites, Feasible src opts f reads s) :
    ∃ a, assign src opts f reads sites = .ok a := by
  suffices ∃ as, Aligned (fun s a => Claimed src opts f s a reads) sites as by
    obtain ⟨as,h⟩ := this
    exact ⟨⟨as,h⟩,assign_claim h⟩
  induction sites with
  | nil => exact ⟨[],.nil⟩
  | cons s ss ih =>
    obtain ⟨as,tail⟩ := ih (fun t ht => haveCodes t (List.mem_cons_of_mem s ht))
    obtain ⟨old,seen,options⟩ := haveCodes s List.mem_cons_self
    by_cases keep : old = action opts old
    · exact ⟨(old,s.word.bytes src)::as,.cons ⟨seen,by simp only [representation,if_pos keep]⟩ tail⟩
    · obtain ⟨i,hi,names,lic⟩ := options.resolve_left keep
      have winner : (s.choose (action opts old).2 (permits src reads f s)).isSome := by
        rw [Site.choose,List.isSome_find?,List.any_eq_true]
        exact ⟨i,hi,by simp [names,lic]⟩
      obtain ⟨code,chosen⟩ := Option.isSome_iff_exists.mp winner
      exact ⟨(old,encode f s.word.len code)::as,.cons ⟨seen,by simp only [representation,if_neg keep,chosen,Option.map_some]⟩ tail⟩

/-- Failure carries a refutation of the original per-site resources. -/
def sourceAssignments (src : ByteArray) (opts : List Names) (f : Format) (reads : List Span) (sites : List Site) :
    Except {_why : String // ¬ ∀ s ∈ sites, Feasible src opts f reads s}
      {as // Aligned (fun s a => Claimed src opts f s a reads) sites as} :=
  match outcome : assign src opts f reads sites with
  | .ok choices => .ok choices
  | .error why => .error ⟨why,fun h => by obtain ⟨_,ok⟩ := assign_of_feasible h; simp_all⟩
end EnrolledFile
