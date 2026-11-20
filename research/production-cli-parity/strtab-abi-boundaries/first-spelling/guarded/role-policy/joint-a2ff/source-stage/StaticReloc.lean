import HandlerOutput
import StructuredParse
import StopStep
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
namespace FirstStage

theorem noExtents (v : View) (b : ByteArray)
    (empty : ∀ i < v.segments.size, v.format.field b v.format.program (v.phBase i) .kind ≠ 2) :
    v.dynamicExtents b v.pht.pos = #[] := by
  unfold View.dynamicExtents
  apply Array.toList_inj.mp
  simp only [Array.toList_filterMap,Array.toList_range]
  apply List.filterMap_eq_nil_iff.mpr
  intro i hi
  have ne := empty i (List.mem_range.mp hi)
  change (if v.format.field b v.format.program (v.phBase i) .kind == 2 then _ else none) = none
  simp [ne]

theorem noSample (b : ByteArray) (v : View) (obtained : view b = .ok v) (fmt : v.format = little)
    (none : v.dynamicExtents b v.pht.pos = #[]) (sample : Format → Nat → RelocationTable → Array InitialWord → α) :
    relocationViews b View.i386ProgramRoles sample = .ok (little,[#[]]) := by
  have machine : v.i386Pages b = Option.none := by
    simp [View.i386Pages,View.linuxI386,fmt,Bind.bind,Option.bind,guard,Alternative.failure]
  simp [relocationViews,obtained,machine,none,fmt,Bind.bind,Except.bind,Pure.pure,Except.pure,List.mapM_cons,List.mapM_nil]

theorem keepsRelocs (a b : ByteArray) (u v : View) (ra : view a = .ok u) (rb : view b = .ok v)
    (fa : u.format = little) (fb : v.format = little)
    (ea : u.dynamicExtents a u.pht.pos = #[]) (eb : v.dynamicExtents b v.pht.pos = #[]) :
    retainRuntimeRelocations a b = .ok () := by
  have old := @noSample (RelocationTable × Bool) a u ra fa ea
  have new := @noSample (RelocationTable × Bool) b v rb fb eb
  unfold retainRuntimeRelocations
  split
  · rfl
  · simp [old,new,Bind.bind,Except.bind,need,pure,Except.pure]; rfl

end FirstStage
#print axioms FirstStage.keepsRelocs
