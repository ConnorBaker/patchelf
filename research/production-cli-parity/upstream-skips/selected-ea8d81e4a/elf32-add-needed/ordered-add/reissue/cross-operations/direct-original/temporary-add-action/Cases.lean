import Tagged
import NoNull
open Patchelf.Elf Patchelf.Elf.ClassView OrderedAdd TemporaryDependency
def old : ByteArray := "libfoo.so".toUTF8
def name : ByteArray := "foo.so".toUTF8
def other : ByteArray := "libc.so.6".toUTF8
def original : List (List ByteArray) := [[old,other],[name,old,name],[],[other,old]]
def composite (xs : List ByteArray) :=
  (DependencyEdit.request [] [name] [(old,name)]).apply
    ((DependencyEdit.request [name] [] []).apply xs)
def direct (xs : List ByteArray) := (DependencyEdit.request [] [] [(old,name)]).apply xs
def checks : List Bool := [
  original.map (fun xs => composite xs == direct xs) == [true,false,true,true],
  composite [name,name] == [], direct [name,name] == [name,name],
  (DependencyEdit.request [] [name] [(name,name)]).apply [name,name] == [],
  (DependencyEdit.request [] [ByteArray.empty] [(old,ByteArray.empty)]).apply
    [ByteArray.empty,ByteArray.empty] == [],
  (DependencyEdit.request [] [ByteArray.mk #[102,0,120]] [(old,ByteArray.mk #[102,0,120])]).apply
    ((DependencyEdit.request [ByteArray.mk #[102,0,120]] [] []).apply []) == [ByteArray.mk #[102]],
  (DependencyEdit.request [] [name] [(old,name)]).tagged
    #[(1,name),(15,name),(1,old),(14,old)] == #[(15,name),(1,name),(14,old)],
  (DependencyEdit.request [] [] [(old,name)]).tagged
    #[(15,name),(1,old),(14,old)] == #[(15,name),(1,name),(14,old)],
  (DependencyEdit.request [] [name] [(old,name)]).tagged
    #[(1,name),(15,other),(1,name),(1,old)] !=
    (DependencyEdit.request [] [] [(old,name)]).tagged #[(15,other),(1,name),(1,old)]]
#eval original.map fun xs => composite xs == direct xs
#eval checks
#print axioms TemporaryDependency.exact_iff
#print axioms TemporaryDependency.tagged_counted_iff
#print axioms TemporaryDependency.counted_of_noNull
