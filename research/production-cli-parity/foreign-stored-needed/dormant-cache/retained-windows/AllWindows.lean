import Selected
import Activation
import Fields
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.ResolutionCache
open Patchelf.Elf.ClassView.DormantFrame
namespace DormantReview

/-- On the source-licensed activation, the reopened file elects the entire prepared
    list of page-backed NOTE windows, with unchanged bytes for every window. -/
theorem windows_useful {src desc : ByteArray} {e : ElfFile} {idx : Nat} {v : View} {p : Dormant}
    (plan : dormant src e idx desc = .ok (v,p)) (format : identify src = .ok v.format)
    (le64 : v.format = ⟨true,false⟩) (fits : p.size < 2^64)
    (headers : StoredNeeded.Licensed src (p.writes v) (footprint src v.format))
    (areas : List RuntimeNoteArea)
    (source : runtimeNoteAreas v src.size (activatedProgram v src p.row p.size) = .ok areas)
    (windows : StoredNeeded.Licensed src (p.writes v) (p.note.descriptor :: areas.map (·.area))) :
    ∃ out, reactivate src e idx desc = .ok out ∧ ClassView.view out = .ok v ∧
      runtimeNoteAreas v out.size (fun j => v.format.field out v.format.program (v.phBase j)) = .ok areas ∧
      (ClassView.view out >>= (·.runtimeCacheNotes out)) = .ok [p.note] ∧
      p.note.descriptor.bytes out = desc ∧ ∀ a ∈ areas, a.area.bytes out = a.area.bytes src := by
  let out := StoredNeeded.emit src (p.writes v)
  have tables := (view_emit_footprint src (p.writes v) v.format format headers).trans (selected plan).1
  have fields := program_override le64 fits headers
  obtain ⟨_,as',selectedAreas,ns,want⟩ := selected plan
  obtain rfl : as' = areas := Except.ok.inj (selectedAreas.symm.trans source)
  obtain ⟨seen,read⟩ := emit_notes source ns windows fields
  refine ⟨out,?_,tables,?_,?_,read.trans want,?_⟩
  · exact activate_of_scalar plan source ns want windows tables fields
  · rw [show (fun j => v.format.field out v.format.program (v.phBase j)) = activatedProgram v src p.row p.size
      from funext (fun j => funext (fields j))]
    simpa [out] using source
  · simp [out,tables,seen,Bind.bind,Except.bind]
  · intro a ha
    exact StoredNeeded.emit_read windows (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a,ha,rfl⟩))

#print axioms windows_useful
end DormantReview
