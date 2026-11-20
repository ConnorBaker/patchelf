import ParentTransport
import Patchelf.Elf.PathVersionNeeds
open Patchelf.Elf ClassView StoredNeeded MappedRequirements
namespace VersionSupport.PoolRecords

def image (v : View) (bytes : ByteArray) (r : PathNameRole) (base : Nat) : Image :=
  ⟨v,bytes,r.layers,⟨r.pool⟩,base⟩

abbrev Root (r : PathNameRole) (base : Nat) :=
  r.rows.filter (·.1 == 0x6ffffffe) = #[(0x6ffffffe,base)]

private theorem selectRoot (h : Root r base) :
    demandRows v bytes r.layers r.rows r.pool = readDemandChain v bytes r.layers ⟨r.pool⟩ base := by
  unfold demandRows
  unfold Root at h
  rw [h]
  rfl

theorem role_ok (a b : Image) (r t : PathNameRole)
    (left : a = image a.view a.bytes r a.base) (right : b = image b.view b.bytes t b.base)
    (sourceRoot : Root r a.base) (targetRoot : Root t b.base) (fmt : b.view.format = a.view.format)
    (size : a.bytes.size ≤ b.bytes.size)
    (source : readDemandChain a.view a.bytes a.pages a.pool a.base = .ok es)
    (frame : ∀ e ∈ es, ValidEntry a b e) :
    PathVersionNeeds.role b.bytes b.view t = PathVersionNeeds.role a.bytes a.view r := by
  have out := chain_ok a b fmt size source frame
  have al := congrArg Image.pages left
  have ap := congrArg Image.pool left
  have bl := congrArg Image.pages right
  have bp := congrArg Image.pool right
  simp only [image] at al ap bl bp
  rw [al,ap] at source
  rw [bl,bp] at out
  unfold PathVersionNeeds.role
  rw [selectRoot sourceRoot,selectRoot targetRoot,source,out]
  change Except.ok _ = Except.ok _
  simp only [List.map_map]
  rfl

end VersionSupport.PoolRecords
#print axioms VersionSupport.PoolRecords.role_ok
