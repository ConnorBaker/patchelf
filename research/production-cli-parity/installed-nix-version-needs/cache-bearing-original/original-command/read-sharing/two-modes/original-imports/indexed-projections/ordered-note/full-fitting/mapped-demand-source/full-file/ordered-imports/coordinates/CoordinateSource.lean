import CoordinateFrame
import SourceImports
open Patchelf.Elf ClassView StoredNeeded PathVersionNeeds VersionSupport Patchelf.Research.Soname
namespace SelectedCoordinates
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

def role (src : ByteArray) (ws : Words) (s t : PathNameSource) (r v : PathNameRole)
    (fmt : t.view.format=s.view.format) (cell : ∀ z, Except String (PLift (physical src ws z))) :
    Except String (PLift (∀ d, OrderedImports.Agree (roleImports src s.view r d) (roleImports (emit src ws) t.view v d))) := do
  let ⟨names⟩ ← demand (v.symbols=r.symbols) "changed relocation-selected names"
  let ⟨h⟩ ← OrderedImports.cellsAt src ws s t r {v with rows:=r.rows} names cell
  let ⟨sel⟩ ← allFacts (P:=fun k : Nat => (roots v).filter (·.1 == k)=(roots r).filter (·.1 == k))
    (fun _ => demand _ "changed selected import coordinate") [6,0x6ffffff0]
  let ⟨ndef⟩ ← demand (defRoots v=#[]) "local version definitions present"
  return ⟨agree h fmt (by intro k hk; unfold address dynamicValue; rw [sel k hk]) ndef⟩
end SelectedCoordinates
