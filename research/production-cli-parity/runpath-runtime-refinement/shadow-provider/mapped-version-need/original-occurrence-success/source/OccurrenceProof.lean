import WindowMeaning
import Patchelf.Elf.NeededSpelling
open Patchelf.Elf ClassView StoredNeeded
namespace Patchelf.Elf.NeededReplacement

private theorem candidate_of_choose {sites : Array PathIndex} {site : PathIndex} {code : Nat}
    (chosen : PathIndex.choose sites text site goals = some code) :
    PathIndex.Candidate sites text site code goals := by
  simp only [PathIndex.choose] at chosen
  split at chosen
  next yes => exact .inl ⟨yes,(Option.some.inj chosen).symm⟩
  next no =>
    obtain ⟨valid,j,mem,atj,prior⟩ := List.find?_eq_some_iff_getElem.mp chosen
    simp only [List.length_range] at mem
    have pos : j = code := by simpa using atj
    cases pos
    exact .inr ⟨Bool.eq_false_iff.mpr no,mem,valid,fun k hk => by simpa using prior k hk⟩

private def pick (m : OccurrenceMaterials) (s : PathIndex) : Except String {i : Nat //
    PathIndex.Candidate m.sites .empty s i m.goals ∧ (s.old ≠ i → m.allowed s = true)} := do
  let ⟨candidate,h⟩ ← stored (PathIndex.choose m.sites .empty s m.goals)
  if ok : s.old = candidate ∨ m.allowed s = true then
    return ⟨candidate,candidate_of_choose h,fun changed => ok.resolve_left changed⟩
  throw "forbidden source occurrence"

private def pickAll (m : OccurrenceMaterials) (ss : List PathIndex) : Except String
    {ps : List (PathIndex × Nat) // ps.map Prod.fst = ss ∧
      ∀ s i, (s,i) ∈ ps → PathIndex.Candidate m.sites .empty s i m.goals ∧
        (s.old ≠ i → m.allowed s = true)} := do
  match ss with
  | [] => return ⟨[],rfl,by simp⟩
  | s :: rest =>
    let ⟨i,h⟩ ← pick m s
    let ⟨tail,rows,later⟩ ← pickAll m rest
    return ⟨(s,i)::tail,by simp [rows],by
      intro t j mem
      rcases List.mem_cons.mp mem with eq | there
      · cases eq; exact h
      · exact later _ _ there⟩

abbrev Original (src : ByteArray) (pairs : List Names) (m : OccurrenceMaterials) (picked : List (PathIndex × Nat)) :=
  occurrenceMaterials src pairs = .ok m ∧ PathIndex.Resources m.format src .empty m.sites m.allowed picked [] m.frame m.goals

theorem solves (original : Original src pairs m picked) :
    occurrencePlan src pairs = .ok (PathIndex.words m.format picked) :=
  occurrencePlan_useful original.1 original.2

def capture (src : ByteArray) (pairs : List Names) :
    Except String (Σ m : OccurrenceMaterials, {ps : List (PathIndex × Nat) // Original src pairs m ps}) := do
  let ⟨m,selected⟩ ← marked (occurrenceMaterials src pairs)
  let ⟨ps,rows,candidates⟩ ← pickAll m m.sites.toList
  if h : Licensed src (PathIndex.words m.format ps) m.frame then
    return ⟨m,ps,selected,⟨rows,candidates⟩,by simpa using h⟩
  throw "source-selected words conflict with retained source bytes"


/-- At a shared word, each source pool interprets the emitted integer through its own goal.
The destination array is the one selected by the actual original-source plan. -/
theorem emitted_name {src pairs m ps} {owner slot : PathIndex} {k code : Nat}
    (source : Original src pairs m ps) (member : (slot,code) ∈ ps)
    (reader : m.sites[k]? = some owner) (same : owner.field = slot.field)
    (fits : code < 256^slot.field.len) :
    owner.pool.lookup (index m.format (owner.field.bytes (emit src (PathIndex.words m.format ps)))) =
      some (m.goals[k]?.getD .empty) := by
  have picked := PathIndex.choose_of_candidate (source.2.1.2 _ _ member).1
  have lookup := PathIndex.lookup_of_choice picked reader same
  have field := assignPathIndices_word source.2 member
  rw [List.append_nil] at field
  rw [same,field,index_encode fits]
  exact lookup
end Patchelf.Elf.NeededReplacement
