import Frozen
import Preferred

theorem returned (file key : ByteArray) (i : Fin file.size) (old mask : UInt8) :
    CoreInfix.preferred file key i old mask = SourceWindow.preferred file key i old mask := by
  have pred (b : UInt8) : decide (b &&& mask = old &&& mask ∧
      ¬ key.data.toList <:+: (file.set i b).data.toList) =
      ((b &&& mask == old &&& mask) && !(FileByte.restrictions file.data key.data i).any (FileByte.forbids b)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',FileByte.exactRestrictions,← FileByte.infix_iff,Bool.not_eq_true]
    rfl
  unfold CoreInfix.preferred SourceWindow.preferred
  rw [funext pred,List.find?_cons]
  dsimp only
  split <;> rename_i h <;> simp only [h, Bool.false_eq_true, ↓reduceIte, FileByte.bytes]

theorem emitted (file key : ByteArray) (i : Fin file.size) (old mask : UInt8) :
    (CoreInfix.preferred file key i old mask).map (file.set i) =
    (SourceWindow.preferred file key i old mask).map (file.set i) := by rw [returned]

theorem observer (file key : ByteArray) :
    decide (¬ key.data.toList <:+: file.data.toList) = !FileByte.contains file.data key.data := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,← FileByte.infix_iff,Bool.not_eq_true,Bool.not_eq_true']

#print axioms returned
#print axioms emitted
#print axioms observer
