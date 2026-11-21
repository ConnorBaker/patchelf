import CacheOutput
import CacheModeRun
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI ResolutionCache.Phases
namespace CacheFitImage.TwoMode
structure Stage (force : Bool) (src text : ByteArray) (dest : String) (pe : ParsedElf) where
  words : Words
  header : ElfHeader
  validation : OriginalComparison.ModeImage.Checked src words header
  changed : src ≠ emit src words
  relocation : retainRuntimeRelocations src (emit src words) = .ok ()
structure Actions (force : Bool) (src text : ByteArray) (pe : ParsedElf) (dest : String) (files : Array String) where
  a : ResolutionCache.Phases.Ready src pe.elf
  mid : ParsedElf
  f : Stage force (emit src a.x.val) text dest mid
  result : ∀ debug, (flagRunActions (args text dest files force) (options dest debug force) true).run (Research.FreshPath.initialPathState src pe) =
    pure ((),cachedState (emit (emit src a.x.val) f.words) f.validation.pe (.common (ResolutionCache.Projection.kept a.after)))
attribute [local irreducible] pathNameSource
structure FullOutput (force : Bool) (src text : ByteArray) (pe : ParsedElf) (dest : String) (files : Array String) where
  originalRoles : {s : PathNameSource // pathNameSource src = .ok (some s)}
  parseOriginal : parse src = .ok pe
  a : Actions force (FileTrailer.split src pe.elf).body text pe dest files
  b : ResolutionCache.Phases.Ready src pe.elf
  words : b.x.val = a.a.x.val
  noteWords : NoteEdit (emit src b.x.val) a.f.words b.v
  shtFrame : Licensed (emit src b.x.val) a.f.words [b.v.sht]
  requested : ∀ debug, ordinaryPathOutput (args text dest files force) (options dest debug force) src true =
    pure (emit (emit src b.x.val) a.f.words)
  parsed : parse (emit (emit src b.x.val) a.f.words) = .ok a.f.validation.pe
  valid : validateBytes (emit (emit src b.x.val) a.f.words) = .ok ()
end CacheFitImage.TwoMode
