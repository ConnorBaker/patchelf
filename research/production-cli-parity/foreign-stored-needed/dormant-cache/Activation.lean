import Patchelf.Elf.ResolutionCache

open Patchelf.Elf Patchelf.Elf.ClassView
open Patchelf.Elf.ResolutionCache

namespace DormantReview
private theorem map_reads {areas : List RuntimeNoteArea} {src dst : ByteArray} {f : Format}
    (eq : ∀ a ∈ areas, a.area.bytes dst = a.area.bytes src) :
    areas.mapM (m := Except String) (fun a => cacheNotesIn f a (a.area.bytes dst)) =
    areas.mapM (m := Except String) (fun a => cacheNotesIn f a (a.area.bytes src)) := by
  induction areas with
  | nil => rfl
  | cons a as ih =>
    simp only [List.mapM_cons, eq a (by simp), ih (fun b hb => eq b (by simp [hb]))]

theorem emit_notes {src : ByteArray} {v : View} {p : Dormant} {areas : List RuntimeNoteArea}
    (s : runtimeNoteAreas v src.size (activatedProgram v src p.row p.size) = .ok areas)
    (notes : RuntimeNoteArea.readAll v.format src areas = .ok [p.note])
    (lic : StoredNeeded.Licensed src (p.writes v) (p.note.descriptor :: areas.map (·.area)))
    (fields : ∀ j slot, v.format.field (StoredNeeded.emit src (p.writes v)) v.format.program (v.phBase j) slot =
      activatedProgram v src p.row p.size j slot) :
    v.runtimeCacheNotes (StoredNeeded.emit src (p.writes v)) = .ok [p.note] ∧
      p.note.descriptor.bytes (StoredNeeded.emit src (p.writes v)) = p.note.descriptor.bytes src := by
  constructor
  · unfold View.runtimeCacheNotes View.notesWith
    rw [show (fun i => v.format.field (StoredNeeded.emit src (p.writes v)) v.format.program (v.phBase i)) =
      activatedProgram v src p.row p.size from funext (fun i => funext (fields i))]
    simp only [StoredNeeded.emit_size, s, Bind.bind, Except.bind]
    unfold RuntimeNoteArea.readAll at *
    rw [map_reads (fun a ha => StoredNeeded.emit_read lic (by simp [List.mem_map.mpr ⟨a,ha,rfl⟩]))]
    exact notes
  · exact StoredNeeded.emit_read lic (by simp)

private theorem note_self (n : RuntimeCacheNote) : (n != n) = false := by
  cases n with | mk _ a r d =>
    cases a; cases r; cases d
    simp [bne, BEq.beq, instBEqRuntimeCacheNote.beq, instBEqSpan.beq]

theorem activate_of_scalar {src desc : ByteArray} {e : ElfFile} {idx : Nat} {v : View} {p : Dormant}
    {areas : List RuntimeNoteArea}
    (plan : dormant src e idx desc = .ok (v,p))
    (s : runtimeNoteAreas v src.size (activatedProgram v src p.row p.size) = .ok areas)
    (notes : RuntimeNoteArea.readAll v.format src areas = .ok [p.note])
    (want : p.note.descriptor.bytes src = desc)
    (lic : StoredNeeded.Licensed src (p.writes v) (p.note.descriptor :: areas.map (·.area)))
    (tables : ClassView.view (StoredNeeded.emit src (p.writes v)) = .ok v)
    (fields : ∀ j slot, v.format.field (StoredNeeded.emit src (p.writes v)) v.format.program (v.phBase j) slot =
      activatedProgram v src p.row p.size j slot) :
    ∃ out, reactivate src e idx desc = .ok out ∧
      (ClassView.view out >>= (·.runtimeCacheNotes out)) = .ok [p.note] ∧ p.note.descriptor.bytes out = desc := by
  obtain ⟨seen, stored⟩ := emit_notes s notes lic fields
  refine ⟨_, ?_, ?_, stored.trans want⟩
  · have eqBytes : (desc != desc) = false := by cases desc with | mk a => change (!(a == a)) = false; simp
    simp [eqBytes,reactivate,plan, tables,seen,stored,want,note_self,Bind.bind,Except.bind,pure,Except.pure]
  · simp [tables,seen,Bind.bind,Except.bind]
end DormantReview
