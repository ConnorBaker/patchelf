import Trial
import Cardinal
open Patchelf Patchelf.Elf ClassView MappedPathSet Patchelf.CLI PathOccurrences
namespace OccurrenceOrder
attribute [local irreducible] pathNameSource acceptElected FileTrailer.split ResolutionCache.cacheOwner
  View.runtimeCacheNotes pathProgramReads replaceMultiplePathsBytes chooseChanged validateBytes
  multiple Patchelf.CLI.PathOccurrences.check
theorem sameStored (src raw : ByteArray) (e : ElfFile) (force : Bool) :
    earlyStored? src raw e force = storedMode? src raw e force := by
  delta earlyStored? storedMode?
  by_cases hn : raw.data.contains 0 = false
  · apply congrArg (fun k => (guard (!raw.isEmpty && !raw.data.contains 0) : Option Unit) >>= k)
    funext _
    apply congrArg (fun k => (pathNameSource src).toOption >>= k)
    funext roles
    cases roles with
    | none => rfl
    | some s =>
      dsimp only
      split
      · rfl
      · congr 1
        funext _
        congr 1
        funext _
        cases hm : multiple s
        · simp only [Bool.not_false, Bool.true_or, guard, ↓reduceIte]
          rfl
        · have no := fun (out : Checked src s raw force) => impossible out hm hn
          simp only [Bool.not_true, Bool.false_or, guard, Bool.false_eq_true, ↓reduceIte]
          simp [no, failure, bind]
  · have ht : raw.data.contains 0 = true := by simpa using hn
    simp only [ht, Bool.not_true, Bool.and_false, guard, Bool.false_eq_true, ↓reduceIte]
    rfl

theorem samePreferred (a : FlagArgs) (opts : Options) (input : ByteArray) :
    earlyPreferred a opts input = preferredPathOutput a opts input := by
  have eq : earlyStored? = storedMode? := by funext a b c d; exact sameStored a b c d
  unfold earlyPreferred preferredPathOutput
  rw [eq]
  apply congrArg (fun k => ordinaryPathInput a input >>= k)
  funext pe
  dsimp only
  cases h : a.has "--no-clobber-old-sections" <;>
    simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;> try rfl
