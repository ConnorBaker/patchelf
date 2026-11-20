import OwnRows
namespace Patchelf.Research.TinyInterpreter
open Elf Elf.ClassView
private theorem kernelRead (b : ByteArray) (v : View) (segment : Segment)
    (first : v.segments.find? (·.kind == 3) = some segment) (extent : segment.file = ⟨512,5⟩)
    (size : b.size = 712) (ending : b[516]? = some 0)
    (window : b.extract 512 517 = newPath.push 0) :
    v.kernelInterpreter b = .ok newPath := by
  have text : (StringTable.mk (newPath.push 0)).lookup 0 = some newPath := by with_unfolding_all rfl
  simp only [View.kernelInterpreter,first,extent,Span.within,size,Span.bytes,
    show 512 + 5 - 1 = 516 from rfl, show 512 + 5 = 517 from rfl,ending,window,text]
  rfl

theorem kernelRequested : (view output >>= fun v => v.kernelInterpreter output) = .ok newPath := by
  have extent := outputExtent
  cases src : view output with
  | error e => rw [src] at extent; cases extent
  | ok v =>
    have choice : (v.segments.find? (·.kind == 3)).map Segment.file = some ⟨512,5⟩ := by
      rw [src] at extent; exact Except.ok.inj extent
    cases first : v.segments.find? (·.kind == 3) with
    | none => simp [first] at choice
    | some p =>
      rw [first] at choice
      exact kernelRead output v p first (Option.some.inj choice) total terminator encodedPath

#print axioms kernelRequested
end Patchelf.Research.TinyInterpreter
