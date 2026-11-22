import FileByte

namespace NarCell
open FileByte

def offset (pre file post : Bytes) (i : Fin file.size) : Fin ((pre ++ file) ++ post).size :=
  ⟨pre.size + i, by simp; omega⟩

theorem embed (pre file post : Bytes) (i : Fin file.size) (b : UInt8) :
    ((pre ++ file) ++ post).set (offset pre file post i) b =
    (pre ++ file.set i b) ++ post := by
  simp only [offset, Array.set_append_left (by simp : pre.size + i < (pre ++ file).size)]
  rw [Array.set_append_right (by simp) (by omega)]
  simp

/-- Ineligible targets impose no condition on the archive. -/
def select (eligible : Bool) (nar key : Bytes) (j : Fin nar.size) (old mask : UInt8) :=
  if eligible then solve nar key j old mask else some old

theorem feasible (eligible : Bool) (pre file post key : Bytes) (i : Fin file.size) (old mask : UInt8) :
    (select eligible ((pre ++ file) ++ post) key (offset pre file post i) old mask).isSome = true ↔
      ∃ b, b &&& mask = old &&& mask ∧
        (eligible = true → contains ((pre ++ file.set i b) ++ post) key = false) := by
  cases eligible
  · simp [select]
  · simp only [select,if_true,true_implies]
    rw [FileByte.complete]
    simp only [embed]
end NarCell
#print axioms NarCell.feasible
