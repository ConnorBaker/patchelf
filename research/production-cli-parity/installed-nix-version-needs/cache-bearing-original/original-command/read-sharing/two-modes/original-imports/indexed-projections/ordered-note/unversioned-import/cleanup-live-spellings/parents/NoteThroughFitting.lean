import NoteEditFrame
import PrefixWrites
import SecondLicense
import FullRetained
open Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases ResolutionCache.Projection
namespace CacheFitImage
def licensedNotes (src : ByteArray) (a : Ready src e) (second : Words) :
    Except String {_n : NoteEdit (emit src a.x.val) second a.v // Licensed src (second ++ a.x.val) []} := do
  let first := a.x.val
  let all := second++first
  let ⟨both⟩ ← Patchelf.Research.Soname.demand (Licensed src all []) "conflicting original assignments"
  let ⟨unchanged⟩ ← Patchelf.Research.Soname.demand (Licensed src first (second.map Prod.fst)) "cache changes a second write"
  let ⟨writes⟩ ← Patchelf.Research.Soname.demand (Licensed src second []) "unbacked fitting writes"
  let valid := secondLicense unchanged writes
  let ⟨final,parsed⟩ ← marked (table src all)
  let prog := fun ws i => field src ws a.v.format a.v.format.program (a.v.phBase i)
  let ⟨areas,old⟩ ← marked (runtimeNoteAreas a.v src.size (prog first))
  let ⟨targets,fresh⟩ ← marked (runtimeNoteAreas a.v src.size (prog all))
  let ⟨geom⟩ ← Patchelf.Research.Soname.demand (final=a.v ∧ targets=areas) "fitting changes original NOTE geometry"
  let ⟨reads⟩ ← Patchelf.Research.Soname.demand (∀ k∈areas, Licensed src second [k.area]) "fitting overlaps retained NOTE"
  have image : view (emit (emit src first) second)=.ok a.v := by
    rw [emit_join]
    exact geom.1 ▸ (view_eq a.enough both).trans parsed
  have oldfield : (fun i => a.v.format.field (emit src first) a.v.format.program (a.v.phBase i))=prog first :=
    funext (fun i => funext (field_eq a.valid _ _ _))
  have newfield : (fun i => field (emit src first) second a.v.format a.v.format.program (a.v.phBase i))=prog all := by
    funext i slot
    rw [← field_eq valid,emit_join]
    exact field_eq both _ _ _ _
  return ⟨⟨valid,by simpa only [emit_size] using a.enough,(view_eq (by simpa only [emit_size] using a.enough) valid).symm.trans image,
    areas,by rw [emit_size,oldfield]; exact old,
    by rw [emit_size,newfield,←geom.2]; exact fresh,fun k h => secondLicense unchanged (reads k h)⟩,both⟩
def notesFrom (src : ByteArray) (a : Ready src e) (second : Words) :=
  (licensedNotes src a second).map Subtype.val
end CacheFitImage
#print axioms CacheFitImage.notesFrom
