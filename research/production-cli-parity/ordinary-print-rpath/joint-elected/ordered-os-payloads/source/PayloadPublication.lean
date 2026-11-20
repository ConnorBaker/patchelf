import OSStoredOwner
import NativeSetFile
namespace Patchelf.Research.NativeSetFile
open Elf ClassView StoredRunpath StoredNeeded

theorem stored_payloads (s : Source v src text r ss i) (records : (qualifyingRecords s).isOk = true)
    (set : setClassPath src text false none page keepOld = .ok middle) :
    PayloadsKept src middle ∧ PayloadsKept middle src := by
  have built := (setClassPath_stored (page:=page) (keepOld:=keepOld)
    s.viewSource s.preparation s.allocation).1
  rw [Except.ok.inj (set.symm.trans built)]
  have after := PathPublication.view_from_records records
  obtain ⟨a,b,ra,rb,forward,backward⟩ := payloads_frame v src _ s.viewSource after (source_payload_license s)
  exact ⟨⟨a,b,ra,rb,forward⟩,⟨b,a,rb,ra,backward⟩⟩

#print axioms stored_payloads
end Patchelf.Research.NativeSetFile
