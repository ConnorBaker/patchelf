import Reback

namespace Reback

/-- Any subrange of the source file window, read at its new backing offset,
    is the original byte sequence. Metadata edits in the pre are arbitrary. -/
theorem copiedWindow (pre original tail : ByteArray) (lo hi i j : Nat)
    (fits : lo+j ≤ min hi original.size) :
    (pre ++ original.extract lo hi ++ tail).extract (pre.size+i) (pre.size+j) =
      original.extract (lo+i) (lo+j) := by
  rw [ByteArray.append_assoc, ByteArray.extract_append_size_add, ByteArray.extract_append]
  have left : j ≤ (original.extract lo hi).size := by rw [ByteArray.size_extract]; omega
  have rest : tail.extract (i-(original.extract lo hi).size) (j-(original.extract lo hi).size) = .empty :=
    ByteArray.extract_eq_empty_iff.mpr (by omega)
  rw [rest,ByteArray.append_empty,ByteArray.extract_extract,Nat.min_eq_left (by omega)]

/-- A successful untyped call has the checked file-and-name meaning. -/
theorem prepend_reads {src out tag name} (h : prepend src tag name = .ok out) :
    Meaning src out tag [name] :=
  Editor.Dynamic.checkedProperty (prependChecked src tag [name]) h

end Reback
