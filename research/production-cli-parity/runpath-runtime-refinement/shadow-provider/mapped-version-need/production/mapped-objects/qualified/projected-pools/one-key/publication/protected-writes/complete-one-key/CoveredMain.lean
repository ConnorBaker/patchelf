import CoveredOne
import OnePublication

namespace Patchelf.Research.NeededPublic
open Elf CLI StoredNeeded NeededReplacement VersionWord.Joint OutputAction

theorem cache_then_write (start : (noRuntimeCache src.size).run src = .ok ((),ss))
    (finish : (noRuntimeCache out.size).run out = .ok ((),ds)) :
    cacheWrite src out dest = writeOutput ⟨dest⟩ out := by
  have left {α β : Type} (x : α) (k : α → IO β) : (pure x >>= k : IO β) = k x := rfl
  unfold cacheWrite
  split
  · simp only [List.forIn_cons,List.forIn_nil,start,finish,IO.ofExcept,left]
  · rfl

theorem covered_main (rawOld : operandBytes old 2 true start = .ok x w)
    (rawNew : operandBytes new 3 true w = .ok y entered)
    (literal : dest.startsWith "@" = false) (named : dest ≠ "")
    (read : Reached src entered)
    (foreign : (src[4]? == some 1 || src[5]? == some 2) = true)
    (proved : CoveredOne src x y 4096) :
    ∃ out, foreignReplaceWithSpelling src [(x,y)] 4096 = .ok out ∧
      main (literalOne old new dest) start = commandAction (writeOutput ⟨dest⟩ out) entered := by
  obtain ⟨basic,⟨_,before⟩,_,_,_,_,out,_,ran,finish,_⟩ := proved
  obtain ⟨other,otherRan,io⟩ := publicOne rawOld rawNew literal named read foreign basic
  cases Except.ok.inj (otherRan.symm.trans ran)
  exact ⟨_,otherRan,by rwa [cache_then_write before finish] at io⟩
end Patchelf.Research.NeededPublic
#print axioms Patchelf.Research.NeededPublic.covered_main
