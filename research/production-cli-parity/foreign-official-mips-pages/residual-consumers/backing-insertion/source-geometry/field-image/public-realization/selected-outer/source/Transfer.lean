import SelectedDispatch
open Patchelf Elf ClassView
namespace Patchelf.Elf.ClassView.SelectedOuter
/-- Only the reached cleaned-input allocator result is needed. The source
preflight has already excluded both earlier candidate branches. -/
theorem public_from_allocator (s : Patchelf.Research.Growth.Outer.Source v src raw)
    (header : view src=.ok v) (scrub : mipsPathSource v src false=.ok cleaned)
    (place : ByteArray → Except String ByteArray)
    (allocator : insertDynamicString cleaned raw 15 false none page false true (mipsPath:=true)=place cleaned)
    (historical : priorGrowth src raw 15 place=.ok out) :
    setClassPath src raw true none page false=.ok out := by
  rw [Patchelf.Research.Growth.Outer.dispatch s header,growth_eq]
  have same : priorGrowth src raw 15
      (fun b => insertDynamicString b raw 15 false none page false true (mipsPath:=true))=
      priorGrowth src raw 15 place := by
    unfold priorGrowth
    cases h : priorversions src <;> simp only [header,scrub,allocator,bind,Except.bind]
  exact same.trans historical
end Patchelf.Elf.ClassView.SelectedOuter
#print axioms Patchelf.Elf.ClassView.SelectedOuter.public_from_allocator
