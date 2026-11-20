import ChosenGrowth
open Patchelf Patchelf.CLI Patchelf.Elf ClassView MappedPathSet
namespace FixedOrigin.Normal
set_option linter.unusedSimpArgs false
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
attribute [local irreducible] pathNameSource retainChanged PathVersionNeeds.check normalize policies setMeaning ResolutionCache.cacheOwner FileTrailer.split replaceMultiplePathsBytes validateBytes PathOccurrences.check
private theorem source_denied (a : SourceRole src text s force) :
    MappedPathSet.check src s text force src =
      .error "requested path or retained symbol/string meaning changed" := by
  simp [MappedPathSet.check,a.requested,checkElected,need,a.capture,a.changed,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw]

theorem stored_output {src text raw : ByteArray} {e : ElfFile}
    (a : SourceRole src text s force) (f : Reopened src text raw s t force)
    (body : (FileTrailer.split src e).body = src)
    (noCache : ResolutionCache.cacheOwner src e = .ok none)
    (absent : s.view.runtimeCacheNotes src = .ok [])
    (reads : (pathProgramReads src e).isEmpty = true)
    (actual : replaceMultiplePathsBytes {forceRpath:=force} src e text = .ok (.bytes raw))
    (valid : validateBytes raw = .ok ()) : storedMode? src text e force = some raw := by
  obtain ⟨checked,registered⟩ := accepted a f
  have cleanup : MappedPathSet.cleanup src s raw = .ok raw := by
    simp [MappedPathSet.cleanup,f.seen,a.skip,pure,Except.pure,bind,Except.bind]
  have finish : MappedPathSet.finish src s text force raw = .ok raw := by
    simp [MappedPathSet.finish,cleanup,checked,Except.toOption,pure,Except.pure,bind,Except.bind]
  have choice : chooseSet src (some s) text force (.ok raw) = .ok raw := by
    simp [chooseSet,source_denied a,finish,bind,Except.bind,pure,Except.pure]
  unfold storedMode?
  have nz : (0 : UInt8) ∉ text.data := by simpa using a.plain
  simp [a.nonempty,nz,a.capture,source_denied a,body,noCache,absent,reads,actual,choice,valid,registered,
    guard,bind,Except.isOk,Option.bind,Except.bind,Except.mapError,Except.toOption,pure,Except.pure] <;> rfl
end FixedOrigin.Normal
#print axioms FixedOrigin.Normal.stored_output
