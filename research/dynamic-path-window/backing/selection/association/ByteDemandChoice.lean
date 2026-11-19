import NoteSwapRemoval
namespace ElfDenotation.ByteDemandChoice
open NoteSwapRemoval
abbrev Demand := Nat × UInt8
abbrev Candidate (count : Nat) := Option (Fin count × Fin count)

def rowOrigin (choice : Candidate count) (i : Nat) : Nat :=
  match choice with
  | none => i
  | some (a,b) => if i = a.val then b.val else if i = b.val then a.val else i

def pull (base : Nat) (choice : Candidate count) (point : Nat) : Nat :=
  match choice with
  | none => point
  | some (a,b) => origin (base+56*a.val) (base+56*b.val) point

/-- Occurrence identities, rather than only kinds, preserve the ordered subsequence. -/
def ordered (significant : Nat → Bool) (choice : Candidate count) : List Nat :=
  (List.range count).filterMap fun i =>
    let old := rowOrigin choice i
    if significant old then some old else none

def accepts (base : Nat) (bytes : Nat → UInt8) (significant : Nat → Bool)
    (demands : List Demand) (choice : Candidate count) : Bool :=
  ordered significant choice == ordered significant (none : Candidate count) &&
    demands.all (fun d => bytes (pull base choice d.1) == d.2)

/-- Identity, then every bounded PHT transposition in source row order. -/
def select (base count : Nat) (bytes : Nat → UInt8) (significant : Nat → Bool)
    (demands : List Demand) : Except String {c : Candidate count // accepts base bytes significant demands c = true} := do
  if fixed : accepts base bytes significant demands (none : Candidate count) then
    return ⟨none,fixed⟩
  let failed := demands.find? (fun d => bytes d.1 != d.2)
  let candidates := (List.finRange count).findSome? fun a =>
    (List.finRange count).findSome? fun b =>
      if failed.all (fun d => pull base (some (a,b)) d.1 != d.1) then
        if good : accepts base bytes significant demands (some (a,b)) then
          some ⟨some (a,b),good⟩ else none
      else none
  let some chosen := candidates | throw "no single PHT exchange satisfies the source demands"
  return chosen

theorem accepted_meaning (choice : Candidate count)
    (accepted : accepts base bytes significant demands choice = true) :
    ordered significant choice = ordered significant (none : Candidate count) ∧
      ∀ d ∈ demands, bytes (pull base choice d.1) = d.2 := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at accepted
  exact accepted

/-- Completeness for the same identity/one-transposition representation family. -/
theorem select_complete
    (available : ∃ choice : Candidate count, accepts base bytes significant demands choice = true) :
    ∃ chosen, select base count bytes significant demands = .ok chosen := by
  by_cases fixed : accepts base bytes significant demands (none : Candidate count) = true
  · exact ⟨⟨none,fixed⟩,by simp [select,fixed,Pure.pure,Except.pure]⟩
  obtain ⟨choice,accepted⟩ := available
  cases choice with
  | none => exact False.elim (fixed accepted)
  | some pair =>
    obtain ⟨a,b⟩ := pair
    let failed := demands.find? (fun d => bytes d.1 != d.2)
    have moved : failed.all (fun d => pull base (some (a,b)) d.1 != d.1) = true := by
      cases first : demands.find? (fun d => bytes d.1 != d.2) with
      | none => simp only [failed,first,Option.all_none]
      | some d =>
        have bad : bytes d.1 ≠ d.2 := by simpa using List.find?_some first
        have read := (accepted_meaning (some (a,b)) accepted).2 d (List.mem_of_find?_eq_some first)
        simp only [failed,first,Option.all_some,bne_iff_ne]
        intro unchanged
        rw [unchanged] at read
        exact bad read
    let offer := fun a b : Fin count =>
      if failed.all (fun d => pull base (some (a,b)) d.1 != d.1) then
        if good : accepts base bytes significant demands (some (a,b)) then
          some (⟨some (a,b),good⟩ : {c : Candidate count // accepts base bytes significant demands c = true}) else none
      else none
    have found : ((List.finRange count).findSome? fun a =>
        (List.finRange count).findSome? (offer a)).isSome := by
      apply List.findSome?_isSome_iff.mpr
      refine ⟨a,by simp,?_⟩
      apply List.findSome?_isSome_iff.mpr
      exact ⟨b,by simp,by simp only [offer,moved,↓reduceIte,accepted,↓reduceDIte,Option.isSome_some]⟩
    obtain ⟨chosen,searched⟩ := Option.isSome_iff_exists.mp found
    refine ⟨chosen,?_⟩
    simp only [select,fixed]
    dsimp only [offer,failed] at searched
    rw [searched]
    rfl
end ElfDenotation.ByteDemandChoice
