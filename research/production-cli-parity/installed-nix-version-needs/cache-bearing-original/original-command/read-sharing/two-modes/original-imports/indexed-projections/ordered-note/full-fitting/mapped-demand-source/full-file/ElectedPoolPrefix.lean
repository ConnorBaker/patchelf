import RuntimePrefix
import JoinedWindows
import CacheModeOutput
open Patchelf.Elf CacheRoles ClassView StoredNeeded ResolutionCache.Phases SourceRuntime
namespace CacheFitImage.TwoMode

theorem FullOutput.fittedPrefix (q : FullOutput force src text pe dest files) :
    let body := (FileTrailer.split src pe.elf).body
    Prefix (emit (emit body q.a.a.x.val) q.a.f.plan.words)
      (emit src (q.a.f.plan.words ++ q.b.x.val)) := by
  let body := (FileTrailer.split src pe.elf).body
  let clean := emit body q.a.a.x.val
  have er := erasedPrefix q.a.a.valid
  have le : body.size ≤ src.size := (splitBodyBytes src pe.elf).1
  have fit : Fits q.a.f.plan.words body.size := by
    intro w hw
    obtain ⟨bound,eq,_⟩ := q.a.f.plan.license.1 w hw
    simp only [emit_size] at bound
    exact ⟨eq ▸ bound,eq⟩
  apply Prefix.of_extract
  · simpa only [emit_size] using le
  · simp only [emit_size]
    rw [q.words,← emit_join]
    apply (congrArg (fun bytes => emit bytes q.a.f.plan.words) er).trans
    exact emit_prefix _ _ _ (by simpa using le) fit

abbrev poolTag (rows : Array (Nat × Nat)) (tag : Nat) :=
  dynamicValue rows tag "runtime string-table coordinate" "missing tag"

end CacheFitImage.TwoMode
#print axioms CacheFitImage.TwoMode.FullOutput.fittedPrefix
