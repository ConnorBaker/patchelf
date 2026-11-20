import CacheModeQualified
import CleanupPlanned
open CacheFitImage.TwoMode Patchelf.Elf ClassView StoredNeeded MappedPathSet
open Patchelf.Elf.ResolutionCache.Phases
def main (args : List String) : IO Unit := do
  let [mode, file, text] := args | throw (IO.userError "mode file text")
  let force := mode == "force"
  let src ← IO.FS.readBinFile file
  let some ⟨⟨_,q⟩,valid⟩ := licensedBuild force (actualPhase force) src text.toUTF8 "dst" #[file]
    | throw (IO.userError "expected concrete proposed plan")
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing source")
  let ws := q.a.f.words ++ q.b.x.val
  have hv : view (emit src ws) = .ok q.b.v := by simpa only [ws,emit_join] using q.noteWords.values.1
  let old := match CleanupProof.cleanupAt src s ws valid q.b.v hv with
    | .error msg => msg
    | .ok _ => "qualified"
  let out := emit src ws
  let checked := match cleanup src s out with
    | .error msg => "error: " ++ msg
    | .ok x => s!"ok, bytes equal = {x == out}"
  IO.println s!"{mode} {text}: supported={supported s}, bounded={bounded s}, old={old}, production={checked}"
