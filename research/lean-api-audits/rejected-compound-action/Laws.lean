import Action
open Patchelf Patchelf.Elf ClassView
namespace CompoundAction
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

theorem single_identity (name old : ByteArray) : StoredNeeded.rename [(old,old)] name = name := by
  simp only [StoredNeeded.rename,List.reverse_cons,List.reverse_nil,List.nil_append,List.lookup_cons,List.lookup_nil]
  split <;> simp_all

def b := String.toUTF8
example : (StoredNeeded.rename [(b "a",b "b"),(b "b",b "c")] (b "a") == b "b") = true := by decide
example : (StoredNeeded.rename [(b "b",b "c")] (StoredNeeded.rename [(b "a",b "b")] (b "a")) == b "c") = true := by decide
example : (StoredNeeded.rename [(b "a",b "b"),(b "a",b "c")] (b "a") == b "c") = true := by decide
#print axioms single_identity
end CompoundAction
