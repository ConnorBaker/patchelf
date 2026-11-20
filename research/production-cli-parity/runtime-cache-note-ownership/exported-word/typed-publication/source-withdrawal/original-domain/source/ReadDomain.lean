import WithdrawDomain
import ReadGrowthResources
import ReadTransferSource
import OwnerInputs
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.Elf.Encoder
namespace Patchelf.Research.WatchedPublication
open FreshPath
def readOriginal (src : ByteArray) (both : Bool) (text : String) (q : Span) (keys : CacheWord.Keys) :
    Except String (Original src both text q keys) := do
  let i ← WithdrawInput.original src both q keys
  let prepared := emit src (i.a.words both)
  let g ← growthResources prepared text {} q
  let t := g.source.placement
  let ⟨original⟩ ← originalRoles src g.source.before
  let n ← UniformNotes.readSource prepared t g.mapped.hdr.v
  let ⟨owner⟩ ← readOwner prepared g.source.pe.elf t n.v g.mapped.hdr.v n.areas
  let ⟨valid,_,encoding⟩ ← readEncoding t
  let ⟨width⟩ ← demand (keys.old.size = 32 ∧ keys.live.size = 32) "hash width"
  let ws := NixReference.EncodedWords.schedule t
  let z := zeroBytes (encodedFileSize t)
  let ⟨licensed⟩ ← demand (Licensed z ws []) "overlapping serializer assignments"
  let ⟨cover⟩ ← NixReference.qualify z ws keys.old []
  let ⟨live⟩ ← demand (NixReference.query g.pool.sec.writeContent keys.live = true) "live source pool occurrence"
  return ⟨i,g,original,n,owner n.input,valid,encoding,width,licensed,cover,NixReference.query_true.mp live⟩
end Patchelf.Research.WatchedPublication
#print axioms Patchelf.Research.WatchedPublication.readOriginal
