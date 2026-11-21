import TracedBuild
import OriginalRoles
import PresentRoles
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI ResolutionCache.Phases CacheFitImage.TwoMode
open OriginalComparison.ForceCLI
def main (args : List String) : IO Unit := do
  let [file,request,mode] := args | throw (IO.userError "input request mode")
  let src ← IO.FS.readBinFile file
  let some text := String.fromUTF8? (← IO.FS.readBinFile request) | throw (IO.userError "request")
  let force := mode=="forced"
  let some ⟨⟨_,q⟩,valid⟩ := tracedBuild force (actualPhase force) src text.toUTF8 "/out" #[file] | throw (IO.userError "planning/cleanup prefix refused")
  let ws := q.a.f.words ++ q.b.x.val
  have root : view (emit src ws) = .ok q.b.v := by simpa only [emit_join] using q.noteWords.values.1
  let table := (ResolutionCache.Projection.view_eq q.b.enough valid).symm.trans root
  IO.eprintln "stage old role admission"
  match deriveRoles q valid table with
  | .error why => IO.println ("old role error: " ++ why)
  | .ok _ => throw (IO.userError "old unexpectedly passed")
