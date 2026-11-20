import Std

namespace Patchelf.Elf.ClassView

def nameSet (names : List ByteArray) : List ByteArray :=
  names.eraseDups.mergeSort (fun a b => (compare a.data b.data).isLE)

@[simp] theorem mem_nameSet : name ∈ nameSet names ↔ name ∈ names := by
  simp [nameSet]

example (a b : ByteArray) (h : a == b) : a = b := eq_of_beq h
example (a : ByteArray) : (a == a) = true := BEq.rfl

def orderedNames (names : List ByteArray) := names.eraseDups.mergeSort

theorem orderedNames_eq (names : List ByteArray) : orderedNames names = nameSet names := by
  unfold orderedNames nameSet
  congr 1
  funext a b
  apply Bool.eq_iff_iff.mpr
  simp [Std.isLE_compare]

end Patchelf.Elf.ClassView
