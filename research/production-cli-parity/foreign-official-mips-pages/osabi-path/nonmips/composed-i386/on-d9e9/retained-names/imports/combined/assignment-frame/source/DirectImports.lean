import ImportGuard
import ConstructedPath
open Patchelf Elf CLI ClassView PoolAppend
namespace ImportPlacement

/-- Derive the import guard on the very subtype-valued output returned by the constructor. -/
def directOutput (input staged text : ByteArray) (tag page : Nat) :
    Except String (PLift (∃ result, Direct.construct staged text tag page=.ok result ∧
                                    Guard input result.val=.ok ())) := do
  let ⟨p,h⟩ ← I386Image.getRead (Direct.prepare staged text tag page)
  let ⟨g⟩ ← PreparedGuard input p.source p.prepared p.sample
  return ⟨⟨_, Direct.construct_of_prepare p h, g⟩⟩
end ImportPlacement
#print axioms ImportPlacement.directOutput
