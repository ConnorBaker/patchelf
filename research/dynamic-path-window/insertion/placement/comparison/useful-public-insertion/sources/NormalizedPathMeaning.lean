import CheckedGapInsertion
namespace ElfDenotation.CheckedGapInsertion
open Growth LocalRoles RoleCore DirectBoundary DirectSpecification

private def normalize (e : EntryMeaning) : EntryMeaning :=
  if e.tag == 6 || e.tag == 0x6ffffef5 then {e with scalar := 0} else e

/-- Coordinate normalization commutes with the independently requested ordered edit. -/
theorem normalized_pathMeaning (request : Option (RequestedEffects.PathMode × Text))
    (xs : List EntryMeaning) :
    (pathMeaning request xs).map normalize = pathMeaning request (xs.map normalize) := by
  have fixed : (request.map fun (mode,text) => (⟨mode.tag,some text,0⟩ : EntryMeaning)).map normalize =
      request.map fun (mode,text) => (⟨mode.tag,some text,0⟩ : EntryMeaning) := by
    cases request with
    | none => rfl
    | some value => obtain ⟨mode,text⟩ := value; cases mode <;> rfl
  have law := RequestedEffects.pathAction_map
    (fun e : EntryMeaning => e.tag == 15 || e.tag == 29)
    (fun e : EntryMeaning => e.tag == 15 || e.tag == 29)
    (fun e _ => e) (fun e _ => e) normalize normalize
    (by intro e; unfold normalize; split <;> rfl)
    (by intro e h; rfl)
    (request.map fun (mode,text) => (⟨mode.tag,some text,0⟩ : EntryMeaning)) xs
  simpa only [pathMeaning, fixed] using law.symm

theorem entries_pathMeaning
    (same : entriesMeaning after = pathMeaning request (entriesMeaning before)) :
    entries after = pathMeaning request (entries before) := by
  change (entriesMeaning after).map normalize = pathMeaning request ((entriesMeaning before).map normalize)
  rw [same, normalized_pathMeaning]

end ElfDenotation.CheckedGapInsertion
