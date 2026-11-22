import CaseRestore
open Patchelf Elf FileTrailer
namespace CaseRestore
theorem empty (changed : (b==parts.body)=false) (raw : parse b=.ok pe)
    (bound : (ownership b pe.elf).stop≤b.size) (none : parts.holes.filter (hasData src)=#[])
    (cut : parts.body.size≤src.size) :
    restore src old parts b=.ok (b++src.extract parts.body.size src.size) := by
  have suffix : src.copySlice parts.body.size b b.size (src.size-parts.body.size)=b++src.extract parts.body.size src.size := by
    simp [ByteArray.copySlice_eq_append,show parts.body.size+(src.size-parts.body.size)=src.size by omega]
  by_cases all : parts.body.size=src.size
  · simp [restore,changed,none,all,pure,Except.pure,bind,Except.bind]
  · simp [restore,changed,none,all,raw,Except.mapError,bind,Except.bind,pure,Except.pure,show ¬(ownership b pe.elf).stop>b.size by omega,suffix]
end CaseRestore
#print axioms CaseRestore.empty
