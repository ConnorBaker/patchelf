import CacheModeOutput
import CleanupSource
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.CLI
open Patchelf.Elf.ResolutionCache.Phases
namespace CacheFitImage.TwoMode
open Research.FreshPath
private theorem leftIO (x : α) (k : α → IO β) : (pure x >>= k : IO β) = k x := rfl
section
attribute [local irreducible] flagRunActions FileTrailer.split FileTrailer.restore MappedPathSet.cleanup parse
  pathNameSource validateBytes ProgramEditSource.ofInput commandSectionNames NoteFrame.check
set_option linter.unusedSimpArgs false in
theorem ordinary_cache (debug : Bool) (src text out : ByteArray) (dest : String) (files : Array String) (pe : ParsedElf)
    (a : Actions force (FileTrailer.split src pe.elf).body text pe dest files) (roles : PathNameSource)
    (opened : parse src = .ok pe) (names : commandSectionNames pe.elf = .ok ())
    (kind : (pe.elf.header.objType != 2 && pe.elf.header.objType != 3) = false)
    (source : pathNameSource src = .ok (some roles))
    (skip : MappedPathSet.supported roles = false ∨ MappedPathSet.bounded roles = false)
    (restore : FileTrailer.restore src pe.elf (FileTrailer.split src pe.elf)
      (emit (emit (FileTrailer.split src pe.elf).body a.a.x.val) a.f.plan.words) = .ok out)
    (small : (FileTrailer.split src pe.elf).body.size ≤ src.size) (size : out.size = src.size)
    (notes : (NoteFrame.common (ResolutionCache.Projection.kept a.a.after)).check out = .ok ())
    (valid : validateBytes out = .ok ()) :
    ordinaryPathOutput (args text dest files force) (options dest debug force) src true = pure out := by
  have clean := Research.Fitting.ordinary_cleanup src out roles skip
  have clobber : (args text dest files force).has "--no-clobber-old-sections" = false := by cases force <;> rfl
  have renames : (args text dest files force).renames.isEmpty = true := by cases force <;> rfl
  have paths : (args text dest files force).pathValue "--set-rpath" = some text := by cases force <;> rfl
  have acted := a.result debug
  unfold initialPathState at acted
  have noGrow : ¬ out.size > (FileTrailer.split src pe.elf).body.size + (src.size-(FileTrailer.split src pe.elf).body.size) := by omega
  rw [ordinaryPathOutput]
  simp only [opened,Except.mapError,IO.ofExcept,leftIO]
  simp only [names,IO.ofExcept,leftIO,kind,Bool.false_eq_true,if_false]
  simp only [clobber,Bool.false_eq_true,if_false,acted,leftIO,cachedState,
    restore,IO.ofExcept,emit_size,noGrow,paths,Option.getD_some,source,clean,renames,
    Bool.false_and,Bool.not_true,notes,valid]
  cases raw : text.data.contains 0 <;> cases multi : PathOccurrences.multiple roles <;>
    cases changed : out != src <;>
    simp only [raw,multi,changed,paths,Option.getD_some,Bool.false_eq_true,Bool.true_eq,if_true,if_false,
      ite_self,source,clean,leftIO,IO.ofExcept,notes,valid,renames,Bool.not_true,Bool.false_and]
end
end CacheFitImage.TwoMode
