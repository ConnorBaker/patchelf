import CacheOutput
import CacheModeRun
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI ResolutionCache.Phases
namespace CacheFitImage.TwoMode
structure Stage (force : Bool) (src text : ByteArray) (dest : String) (pe : ParsedElf) where
  plan : OriginalComparison.Source (options dest false force) src text pe.elf
  header : ElfHeader
  validation : OriginalComparison.ModeImage.Checked src plan.words header
  changed : src ≠ emit src plan.words
  relocation : retainRuntimeRelocations src (emit src plan.words) = .ok ()
structure Actions (force : Bool) (src text : ByteArray) (pe : ParsedElf) (dest : String) (files : Array String) where
  a : ResolutionCache.Phases.Ready src pe.elf
  mid : ParsedElf
  f : Stage force (emit src a.x.val) text dest mid
  result : ∀ debug, (flagRunActions (args text dest files force) (options dest debug force) true).run (Research.FreshPath.initialPathState src pe) =
    pure ((),cachedState (emit (emit src a.x.val) f.plan.words) f.validation.pe (.common (ResolutionCache.Projection.kept a.after)))
structure FullOutput (force : Bool) (src text : ByteArray) (pe : ParsedElf) (dest : String) (files : Array String) where
  parseOriginal : parse src = .ok pe
  a : Actions force (FileTrailer.split src pe.elf).body text pe dest files
  b : ResolutionCache.Phases.Ready src pe.elf
  words : b.x.val = a.a.x.val
  noteWords : NoteEdit (emit src b.x.val) a.f.plan.words b.v
  shtFrame : Licensed (emit src b.x.val) a.f.plan.words [b.v.sht]
  requested : ∀ debug, ordinaryPathOutput (args text dest files force) (options dest debug force) src true =
    pure (emit (emit src b.x.val) a.f.plan.words)
  parsed : parse (emit (emit src b.x.val) a.f.plan.words) = .ok a.f.validation.pe
  valid : validateBytes (emit (emit src b.x.val) a.f.plan.words) = .ok ()
end CacheFitImage.TwoMode
