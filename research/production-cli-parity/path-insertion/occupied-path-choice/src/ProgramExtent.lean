import CertifiedWitness
import OccupiedPath

namespace Patchelf.Research.SourceStage.JointOrdinary
open Elf ClassView ClassWrites ProductionInsertion

open Patchelf.Research.OccupiedPath (programExtent)

theorem emit_extent (j : Admission src s) : programExtent (emit j).val = programExtent src := by
  let a := j.a
  let v := a.v
  let p := a.placement src s 29
  let payload := a.payload src s
  let w := stagedView v src p
  let packet := j.material
  have m := packet.materials
  have machine : sourceHeader src .machine ≠ 8 := by
    simpa only [m.geometry.format,sourceHeader] using j.machine
  obtain ⟨mid,stage,set,parsed,_,_⟩ := original_insert a src s packet.ns packet.old packet.di
    packet.po packet.dynOwner 4096 j.operation m machine j.loadType j.retained
  have output := Except.ok.inj ((emit j).property.1.symm.trans set)
  obtain ⟨_,built,r⟩ := staged_reads v src p a.pool payload m.free m.fits m.geometry
  rw [stage] at built; cases built
  have sm := source_metadata _ _ _ m.geometry m.seen m.bounds
  change v = metadata (sourceHeader src) (originalProg src) (originalSec src) at sm
  have shape : w.format = v.format ∧ w.pht = v.pht ∧ w.segments.size = v.segments.size ∧ w.names = v.names := table_shape (p := p) sm
  have hf := m.geometry.headerFits
  have selected := selected_program _ _ _ m.fits m.phClear sm hf
  have elected := (uniqueKinds (kinds_equal _ _ _ sm hf selected)).trans m.id
  have count : v.segments.size = sourceHeader src .phnum := by rw [sm]; simp [metadata,tabulate]
  let i := packet.di.val
  have hi : i < sourceHeader src .phnum := count ▸ packet.di.isLt
  have wb : w.phBase i = pbase src i := by simp [w,View.phBase,metadata,hf.ph]
  have vb (n : Nat) : v.phBase n = pbase src n := by rw [sm]; simp [View.phBase,metadata,hf.ph]
  have ps : p.poolSize = payload.size := m.payloadSize
  have fits : p.off+payload.size ≤ mid.size := by rw [r.size,←ps]; exact m.copyFits
  have prior : w.pht.pos+w.segments.size*w.format.program.size ≤ p.off := by
    rw [shape.2.1,shape.2.2.1,shape.1]; exact m.afterPHT
  have ni : i < w.segments.size := by change i < (stagedView v src p).segments.size; rw [shape.2.2.1]; exact packet.di.isLt
  have fields := program_fields_after_copy w payload mid p.off fits prior ⟨i,ni⟩
  have eval (b : ByteArray) (x : View) (seen : view b = .ok x)
      (id : uniqueIndex x.segments (·.kind == 2) "runtime DYNAMIC" = .ok i) :
      programExtent b = .ok (x.format.field b x.format.program (x.phBase i) .fileSize) := by
    simp [programExtent,seen,id,Bind.bind,Except.bind,pure,Except.pure]
  rw [output,eval _ w parsed elected,eval _ v m.seen m.id]
  apply congrArg Except.ok
  change w.format.field (copyPool payload mid p.off) w.format.program (w.phBase i) .fileSize =
    v.format.field src v.format.program (v.phBase i) .fileSize
  rw [fields]
  change le64.field mid le64.program (w.phBase i) .fileSize = _
  rw [wb,r.ph i hi,foreign_program _ _ _ sm hf selected i hi m.different]
  change originalProg src i .fileSize = v.format.field src v.format.program (v.phBase i) .fileSize
  rw [show v.format = le64 from m.geometry.format,vb i]

end Patchelf.Research.SourceStage.JointOrdinary
