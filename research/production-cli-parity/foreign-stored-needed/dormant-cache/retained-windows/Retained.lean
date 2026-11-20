import AllWindows
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.ResolutionCache
open Patchelf.Elf.ClassView.DormantFrame
namespace DormantReview

/-- The independent observer can decode any field of a retained mapped NOTE, including its
    entire bounded byte window. Its projection includes the original program index. -/
def observeWindows (obs : RuntimeNoteArea → ByteArray → α) (file : ByteArray) (xs : List RuntimeNoteArea) :=
  xs.map (fun a => obs a (a.area.bytes file))

theorem observe_retained (obs : RuntimeNoteArea → ByteArray → α) {src dst : ByteArray}
    {before after : List RuntimeNoteArea} (row : Nat)
    (other : after.filter (·.segment != row) = before.filter (·.segment != row))
    (same : ∀ a ∈ after, a.area.bytes dst = a.area.bytes src) :
    observeWindows obs dst (after.filter (·.segment != row)) =
      observeWindows obs src (before.filter (·.segment != row)) := by
  rw [← other]
  apply List.map_congr_left
  intro a ha
  rw [same a (List.mem_filter.mp ha).1]

theorem retained_useful {src desc : ByteArray} {e : ElfFile} {idx : Nat} {v : View} {p : Dormant}
    (plan : dormant src e idx desc = .ok (v,p)) (format : identify src = .ok v.format)
    (le64 : v.format = ⟨true,false⟩) (fits : p.size < 2^64)
    (headers : StoredNeeded.Licensed src (p.writes v) (footprint src v.format))
    {before after : List RuntimeNoteArea}
    (old : runtimeNoteAreas v src.size (fun j => v.format.field src v.format.program (v.phBase j)) = .ok before)
    (projected : runtimeNoteAreas v src.size (activatedProgram v src p.row p.size) = .ok after)
    (sameRows : after.filter (·.segment != p.row) = before.filter (·.segment != p.row))
    (windows : StoredNeeded.Licensed src (p.writes v) (p.note.descriptor :: after.map (·.area)))
    (obs : RuntimeNoteArea → ByteArray → α) :
    ∃ out, reactivate src e idx desc = .ok out ∧ ClassView.view out = .ok v ∧
      (ClassView.view out >>= (·.runtimeCacheNotes out)) = .ok [p.note] ∧ p.note.descriptor.bytes out = desc ∧
      ((runtimeNoteAreas v out.size (fun j => v.format.field out v.format.program (v.phBase j))).map
        (fun areas => observeWindows obs out (areas.filter (·.segment != p.row)))) =
      ((runtimeNoteAreas v src.size (fun j => v.format.field src v.format.program (v.phBase j))).map
        (fun areas => observeWindows obs src (areas.filter (·.segment != p.row)))) := by
  obtain ⟨out,run,table,areas,seen,wanted,frame⟩ := windows_useful plan format le64 fits headers after projected windows
  refine ⟨out,run,table,seen,wanted,?_⟩
  rw [old,areas]
  exact congrArg Except.ok (observe_retained obs p.row sameRows frame)


#print axioms retained_useful
end DormantReview
