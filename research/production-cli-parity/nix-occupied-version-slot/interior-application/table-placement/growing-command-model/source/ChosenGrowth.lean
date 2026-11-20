import OriginalResources
import ForcedPublish
open Patchelf Patchelf.CLI Patchelf.Elf ClassView MappedPathSet
namespace FixedOrigin.Normal
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
set_option linter.unusedSimpArgs false
attribute [local irreducible] pathNameSource PathVersionNeeds.check retainChanged setMeaning normalize policies initialObjectsAt validateBytes replaceMultiplePathsBytes checkElected

structure SourceRole (src text : ByteArray) (s : PathNameSource) (force : Bool) where
  capture : pathNameSource src = .ok (some s)
  requested : hasRequestRole s text = true
  changed : (normalize s.meaning == setMeaning s.meaning text force) = false
  plain : text.data.contains 0 = false
  visible : InterpSection.visible text = text
  nonempty : text.isEmpty = false
  single : PathOccurrences.multiple s = false
  skip : supported s = false

structure Reopened (src text out : ByteArray) (s t : PathNameSource) (force : Bool) : Prop where
  seen : pathNameSource out = .ok (some t)
  meaning : normalize t.meaning = setMeaning s.meaning text force
  policy : (policies t == policies s) = true
  reloc : retainRuntimeRelocations src out = .ok ()
  objects : ∃ pre post, initialObjectsAt src s = .ok pre ∧ initialObjectsAt out t = .ok post ∧
    retainObjectValues src out pre post = .ok ()
  version : PathVersionNeeds.check src s out t = .ok ()

private theorem retained (a : SourceRole src text s force) (f : Reopened src text out s t force) :
    retainChanged src out = .ok () := by
  obtain ⟨pre,post,first,last,objs⟩ := f.objects
  by_cases same : (out == src) = true
  · simp [retainChanged,same,pure,Except.pure]
  · simp [retainChanged,same,initialObjects,a.capture,f.seen,first,last,objs,f.reloc,pure,Except.pure,bind,Except.bind]

theorem accepted (a : SourceRole src text s force) (f : Reopened src text out s t force) :
    MappedPathSet.check src s text force out = .ok out ∧
    PathOccurrences.check src s text force out = .ok out := by
  have nozero : (0 : UInt8) ∉ text.data := by simpa using a.plain
  have self : (normalize t.meaning == setMeaning s.meaning text force) = true := by
    rw [f.meaning]; exact BEq.rfl
  have elected : checkElected src s t text force out = .ok out := by
    simp [checkElected,a.requested,self,f.policy,need,retained a f,f.version,pure,Except.pure,bind,Except.bind]
  constructor
  · simp [MappedPathSet.check,a.requested,need,f.seen,elected,pure,Except.pure,bind,Except.bind]
  · simp [PathOccurrences.check,f.seen,a.single,nozero,a.plain,a.visible,elected,PathOccurrences.checkCounted,need,pure,Except.pure,bind,Except.bind]
end FixedOrigin.Normal
#print axioms FixedOrigin.Normal.accepted
