import NamedSectionTable
import SharedLoadGeometry
import InsertionContext
namespace ElfDenotation.TypedGapInsertion.ContextReads
open Growth Growth.FormatSpec NameOnly.RuntimeCore ScheduleAudit ScheduleMaterialization NamedSectionTable

/-- The two origins are allowed to differ or to share unrelated roles. Each final value
is compared only to this consumer's elected string of bytes. -/
def window? (src : Buffer) (w : ProgramSchedule src.size) (ps : List Program)
    (address width off : Nat) (wanted : Bytes width) : Bool :=
  match mapped (segments ps) address width with
  | .error _ => false
  | .ok mem => decide (address + width ≤ 2^64 ∧ mem+width ≤ src.size ∧ off+width ≤ src.size) &&
    (List.finRange width).all fun i =>
      wordAt src w (mem+i.val) == wanted i && wordAt src w (off+i.val) == wanted i

theorem readWindow (src : Buffer) (w : ProgramSchedule src.size) (ps : List Program)
    (address width off : Nat) (wanted : Bytes width) (accepted : window? src w ps address width off wanted = true) :
    ∃ ext, mapExtent (w.emit src) ps address width = .ok ext ∧
      extentBytes ext = toByteArray wanted ∧ off+width ≤ (w.emit src).size ∧
      ByteArray.mk (Array.ofFn fun i : Fin width => (w.emit src).byte (off+i.val)) = toByteArray wanted := by
  cases maps : mapped (segments ps) address width with
  | error e => simp [window?, maps] at accepted
  | ok mem =>
    simp only [window?,maps,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
      List.mem_finRange,true_implies,beq_iff_eq] at accepted
    have sz : (w.emit src).size = src.size := by simp [ProgramSchedule.emit,eagerBuffer_eq]
    let e : Extent (w.emit src) ps := ⟨address,mem,width,accepted.1.1,maps,sz ▸ accepted.1.2.1⟩
    refine ⟨e,SharedLoadGeometry.mapExtent_complete e,?_,sz ▸ accepted.1.2.2,?_⟩
    · change toByteArray _ = toByteArray _
      congr 1
      funext i
      have bound : mem+i.val < (w.emit src).size := by
        have iw : i.val < width := i.isLt; have := accepted.1.2.1; omega
      have point := (emit_wordAt src w (mem+i.val)).trans (accepted.2 i).1
      simpa only [Buffer.byte,dite_eq_left bound,Field.getBytes,Field.index,e] using point
    · change toByteArray _ = toByteArray _
      congr 1
      funext i
      exact (emit_wordAt src w (off+i.val)).trans (accepted.2 i).2

end ElfDenotation.TypedGapInsertion.ContextReads
