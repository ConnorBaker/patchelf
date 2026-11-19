import ShrinkSpanFrame
import FixedRemovalMeaning
namespace ElfDenotation.SameRootShrink
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore LocalRoles RoleCore UsefulConstruction SharedDocument

/-- A successful first-NULL reader depends on its live rows and the reached stop. -/
theorem prefix_replay (old : dynamicPrefix src order off fuel = .ok rows)
    (growth : src.size ≤ target.size)
    (agree : ∀ j : Fin ((rows.length+1)*16), target.byte (off+j.val) = src.byte (off+j.val)) :
    dynamicPrefix target order off fuel = .ok rows := by
  obtain ⟨enough,last,stop,lastRead⟩ := dynamicPrefix_terminal old
  have replay (k : Nat) (hk : k ≤ rows.length) (r : NameOnly.RuntimeCore.Dynamic)
      (read : ((Schema.readRow order (dynamic .elf64) (off+k*16)).run src).value = .ok r) :
      ((Schema.readRow order (dynamic .elf64) (off+k*16)).run target).value = .ok r := by
    have same := (Schema.readRow order (dynamic .elf64) (off+k*16)).replay src target r read growth (by
      intro i member
      obtain ⟨lo,hi⟩ := Schema.readRow_support order (dynamic .elf64) _ src i member
      change i < off+k*16+16 at hi
      have j : i-off < (rows.length+1)*16 := by omega
      simpa only [Nat.add_sub_of_le (by omega : off ≤ i)] using (agree ⟨i-off,j⟩).symm)
    exact (congrArg Outcome.value same).trans read
  exact dynamicPrefix_of_rows rows (dynamicPrefix_nonzero old) enough
    (fun i => replay i.val i.isLt.le _ (dynamicPrefix_row old _ i.isLt)) last stop (replay _ (by rfl) _ lastRead)

theorem actual_prefix (before : DirectBoundary.Boundary src) (s : Source before index)
    (clear : MetadataClear before index before.image.layout.program.offset.val
      (before.image.layout.program.fileSize.val-16)) :
    ∃ target, construct src before = .ok target ∧ dynamicPrefix target before.image.order
      before.image.layout.program.offset.val ((before.image.layout.program.fileSize.val-16)/16) =
      .ok before.image.dynamic.rows.tail := by
  obtain ⟨target,built,sz,_,shift⟩ := construct_frames before s
  have nonempty : before.image.dynamic.rows ≠ [] := by
    intro h
    have tags := s.tags
    simp [h,FixedRootRemoval.leadingPath] at tags
  obtain ⟨head,tail,rows⟩ := List.exists_cons_of_ne_nil nonempty
  have tight := (Bool.and_eq_true_iff.mp s.tight).1
  have extent : before.image.layout.program.fileSize.val = (tail.length+2)*16 := by
    simpa only [rows,List.length_cons,Nat.add_assoc,beq_iff_eq] using tight
  obtain ⟨e,mapped,offset,_,_⟩ := source_dynamic_extent before
  have fit : before.image.layout.program.offset.val+before.image.layout.program.fileSize.val ≤ src.size := by
    simpa only [offset,(mapExtent_fields mapped).2] using e.fits
  have old := FixedRootRemoval.emit_dynamic before head tail rows extent fit ((before.image.layout.program.fileSize.val-16)/16)
    (by omega)
  refine ⟨target,built,?_⟩
  rw [show before.image.dynamic.rows.tail = tail from congrArg List.tail rows]
  apply prefix_replay old (by rw [FixedRootRemoval.emit_size,sz])
  intro j
  have h : j.val < before.image.layout.program.fileSize.val-16 := by have := j.isLt; omega
  have same := (shift clear ⟨j.val,h⟩).trans
    (FixedRootRemoval.emit_byte src before.image.layout.program.offset.val before.image.layout.program.fileSize.val s.tailFits ⟨j.val,h⟩).symm
  exact same
end ElfDenotation.SameRootShrink
