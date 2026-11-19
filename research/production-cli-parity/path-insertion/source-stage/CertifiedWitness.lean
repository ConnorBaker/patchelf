import NativePublic
import RetainedAtResult

namespace Patchelf.Research.SourceStage.JointOrdinary
open Elf ClassView ProductionInsertion

/-- Compute the existing writer once and attach the properties established by native_public. -/
private def witnessed (r : Except ε α) {P : α → Prop} (h : ∃ x, r = .ok x ∧ P x) :
    {x : α // r = .ok x ∧ P x} :=
  match r with
  | .ok x => ⟨x, by simpa using h⟩
  | .error _ => False.elim (by simp at h)

def emit (j : Admission src s) :=
  witnessed (setClassPath src s.toUTF8 false none 4096 false) (native_public j)

theorem emit_retained (j : Admission src s) :
    ∃ w, view (emit j).val = .ok w ∧ ∀ i (hi : i < j.a.v.segments.size),
      let old := j.a.v.segments[i]
      RetainedSegments.foreign old = true →
        w.segments[i]? = some old ∧ old.file.bytes src = old.file.bytes (emit j).val := by
  let m := j.material
  have machine : sourceHeader src .machine ≠ 8 := by
    simpa only [m.materials.geometry.format,sourceHeader] using j.machine
  obtain ⟨_,w,run,parsed,_,_,keep⟩ := retained_at_result j.a src s m.ns m.old m.di m.po m.dynOwner
    4096 j.operation m.materials machine j.loadType j.retained
  exact Except.ok.inj (run.symm.trans (emit j).property.1) ▸ ⟨w,parsed,keep⟩

def writeExample (source destination text : String) : IO Unit := do
  let src ← IO.FS.readBinFile source
  let packet ← IO.ofExcept (read src text)
  IO.FS.writeBinFile destination (emit packet).val

end Patchelf.Research.SourceStage.JointOrdinary
