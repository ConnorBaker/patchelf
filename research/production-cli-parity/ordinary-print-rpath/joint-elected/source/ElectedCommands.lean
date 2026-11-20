import ElectedRoundtrip
import Inverse
import CacheRemoval
namespace Patchelf.Research.NativeSetFile.Elected
open Elf CLI ClassView StoredRunpath CommonPool StoredNeeded

/-- The additional resources are all functions of the original file and the two
planned scalar writes. Neither standalone removal nor its output is evaluated here. -/
structure Ready (src text : ByteArray) extends Admitted src text where
  inverse : CopyRoom src (putWords view src reading trace index) reading trace index
  cacheFrame : (qualifyCacheFrame src (putWords view src reading trace index)).isOk = true

def qualify (src text : ByteArray) : Except String (Ready src text) := do
  let a ← admit src text
  let ws := putWords a.view src a.reading a.trace a.index
  let ⟨inv⟩ ← fact (CopyRoom src ws a.reading a.trace a.index)
  let ⟨_,cq⟩ ← marked (qualifyCacheFrame src ws)
  return ⟨a,inv,by change (qualifyCacheFrame src ws).isOk = true; rw [cq]; rfl⟩

theorem Ready.commands (a : Ready src text) : ∃ middle refs, Roundtrip src text middle a.reading refs := by
  obtain ⟨middle,refs,stage⟩ := a.toAdmitted.setPrint
  have built := (setClassPath_stored (page:=4096) (keepOld:=false)
    a.source.viewSource a.source.preparation a.source.allocation).1
  have same := Except.ok.inj (stage.set.symm.trans built)
  rw [same] at stage
  exact ⟨_,_,join_roundtrip a.toAdmitted stage (copy_inverse a.source a.inverse)
    (cache_of_qualified a.cacheFrame) (PathPublication.reverse_from_records a.records)⟩

#print axioms Ready.commands
end Patchelf.Research.NativeSetFile.Elected
