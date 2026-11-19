import NamedVersionResources
namespace ElfDenotation.TypedGapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore ScheduleAudit ScheduleMaterialization SharedDefinitionProbe UsefulConstruction GapInsertion
open OwnerCatalogue VersionWindowReplay NamedSectionTable GapLoadGeometry

private def separated? (a n b m : Nat) : Bool := decide (a+n ≤ b ∨ b+m ≤ a)

private def clearVersion? (fileSize phoff phCount : Nat) (post : List (Nat × Nat))
    (dynOff dynSize poolOff poolSize : Nat) (w : Versions.Window) : Bool :=
  w.offset+w.size ≤ fileSize &&
  separated? phoff (phCount*56) w.offset w.size &&
  (post.all fun pair => separated? pair.1 8 w.offset w.size) &&
  separated? dynOff dynSize w.offset w.size && separated? poolOff poolSize w.offset w.size

private theorem clear_sound
    (h : clearVersion? fileSize phoff phCount post dynOff dynSize poolOff poolSize w = true) :
    ClearVersionWindow fileSize phoff phCount post dynOff dynSize poolOff poolSize w := by
  simp only [clearVersion?,separated?,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨fit,pht⟩,fields⟩,dyn⟩,pool⟩ := h
  exact ⟨fit,pht,fields,dyn,pool⟩

def versionSourceProfile? (source : Buffer) (before : DirectBoundary.Boundary source)
    (mode : RequestedEffects.PathMode) (path : Text) (rx rw relro : Program)
    (ri wi li di sym got ss ps : Nat) (rule : Rule) (selection : Option FamilySelection) : Bool :=
  match selection with
  | none => true
  | some f =>
    let poolSize := requestedPoolSize before mode path
    let backing := sourceBacking true source before mode path rw relro wi li
    let offsets := sourceOffsets before.image.programs rw rx wi ri backing poolSize
    let post := (sourceFields true source before mode path rx rw relro ri wi li di sym got ss ps).drop 17
    let clear := clearVersion? source.size before.image.header.phoff.val before.image.programs.length post
      (rw.offset.val-backing) (requestedDynamicSize before mode path) (rx.offset.val+rx.fileSize.val) poolSize
    match remainingWindows (before.image.programs.zipIdx.map (GapLoadDesired.loadDesired rw rx wi ri backing poolSize)) f.address with
    | [width] =>
      clear f.runtime && clear f.sectionArea && f.runtime.size ≤ width &&
      offsets f.address 16 == [f.runtime.offset] && offsets f.address width == [f.runtime.offset] &&
      16 ≤ width && f.address+width ≤ 2^64 && f.runtime.offset+width ≤ 2^64 &&
      f.runtime.offset+width ≤ source.size &&
      (match rule.window with
       | .boundedFile => true
       | .mappedSection => offsets f.address f.sectionArea.size == [f.sectionArea.offset] &&
          f.address+f.sectionArea.size ≤ 2^64)
    | _ => false

theorem versionSourceProfile?_sound {selected : Option FamilySelection}
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (checked : versionSourceProfile? source before mode path rx rw relro ri wi li di sym got ss ps rule selected = true) :
    VersionSourceProfile c rule selected := by
  cases selected with
  | none => exact ⟨by simp,by simp,by simp⟩
  | some f =>
    cases remaining : remainingWindows (before.image.programs.zipIdx.map (GapLoadDesired.loadDesired rw rx wi ri
      (sourceBacking true source before mode path rw relro wi li) (requestedPoolSize before mode path))) f.address with
    | nil => simp [versionSourceProfile?,remaining] at checked
    | cons width tl =>
      cases tl with
      | cons _ _ => simp [versionSourceProfile?,remaining] at checked
      | nil =>
       simp only [versionSourceProfile?,remaining,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at checked
       obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨r,s⟩,growth⟩,initial⟩,full⟩,head⟩,limit⟩,physical⟩,file⟩,policy⟩ := checked
       constructor
       · intro selected eq
         cases eq
         exact ⟨clear_sound r,clear_sound s⟩
       · intro selected eq
         cases eq
         exact ⟨width,growth,remaining,initial,full,head,limit,physical,file⟩
       · intro selected eq mapped
         cases eq
         simpa only [mapped,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] using policy
end ElfDenotation.TypedGapInsertion
