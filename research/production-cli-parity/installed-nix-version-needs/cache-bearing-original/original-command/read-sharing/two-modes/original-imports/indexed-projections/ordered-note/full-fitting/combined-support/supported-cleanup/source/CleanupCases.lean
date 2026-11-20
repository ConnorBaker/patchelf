import CleanupPlanned
import PlainInputs
import PlainWrites
import SourceResume
open Patchelf Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases ResolutionCache.Projection
open Patchelf.Research.Soname
namespace CleanupProof
set_option maxRecDepth 4096

def sourceCase (src text : ByteArray) (force : Bool) : Except String ByteArray := do
  let pe ← (parse src).mapError (fun _ => "source parse")
  let some a := sourceReady src pe.elf | throw "source cache"
  let some ⟨mid,_⟩ := typedReadSource src a.x.val a.valid a.enough pe.elf pe.isValid a.n
    | throw "original erase validity"
  let some p := PlainForce.acquire (emit src a.x.val) text mid.elf | throw "original fitting plan"
  let ws := p.writes force ++ a.x.val
  let ⟨valid⟩ ← demand (Licensed src ws []) "original words disagree"
  let ⟨v,tables⟩ ← marked (table src ws)
  let ⟨some before,_read⟩ ← marked (pathNameSource src) | throw "source roles"
  let ⟨_fixed⟩ ← cleanupAt src before ws valid v ((view_eq a.enough valid).trans tables)
  return emit src ws
end CleanupProof

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "fixture directory")
  let src ← IO.FS.readBinFile (dir++"/cached-consumer.so")
  for (force,name) in [(false,"ordinary.so"),(true,"forced.so")] do
    let known ← IO.FS.readBinFile (dir++"/"++name)
    IO.println s!"mode={force} source-only={match CleanupProof.sourceCase src ".".toUTF8 force with
      | .error e => "REFUSED: "++e
      | .ok out => s!"ok equal-pinned={out == known} size={out.size}"}"
  IO.println s!"equal-prefix '$': {match CleanupProof.sourceCase src "$".toUTF8 true with
    | .error e => e
    | .ok _ => "accepted"}"
