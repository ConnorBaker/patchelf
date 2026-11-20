import CanonicalModel
import PoolSliceRead
import SonameProjection
open Patchelf Patchelf.Elf ClassView StoredNeeded
open Patchelf.Research.Soname
namespace OriginalComparison.ModeImage
open OriginalComparison.ModeValidity
deriving instance DecidableEq, ReflBEq, LawfulBEq for Span
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

instance (src : ByteArray) (ws : Words) (off : Nat) (force : Bool) : Decidable (EntryResource src ws off force) := by
  unfold EntryResource
  by_cases h : (Decode.decodeDynEntry src off).tag = .rpath ∨ (Decode.decodeDynEntry src off).tag = .runpath
  · simp only [h,ite_true]; infer_instance
  · simp only [h,ite_false]; infer_instance

structure Bridge (src : ByteArray) (ws : Words) (h : ElfHeader)
    (di pi lo n : Nat) (text : ByteArray) (force : Bool) : Prop where
  dynBound : di < (rows src h).size
  poolBound : pi < (rows src h).size
  dynKind : (rows src h)[di].type = Layout.ShType.SHT_DYNAMIC
  poolKind : (rows src h)[pi].type = Layout.ShType.SHT_STRTAB
  equality : model src ws h =
    ((original src h).updateSectionContent pi (.strtab ⟨rewritePathRange ((field (rows src h)[pi]).bytes src) lo (lo+n) text⟩)).updateSectionContent di
      (.dynamic ((Decode.decodeDynamic src (rows src h)[di].offset.val ((rows src h)[di].size.val/16)).map (retag force)))

def canonicalResources (src : ByteArray) (ws : Words) (h : ElfHeader)
    (di pi lo width n : Nat) (text : ByteArray) (force : Bool) :
    Except String (PLift (Resource src ws h ∧ Bridge src ws h di pi lo n text force)) := do
  let ⟨db⟩ ← demand (di < (rows src h).size) "DYNAMIC section index"
  let ⟨pb⟩ ← demand (pi < (rows src h).size) "string section index"
  let d := (rows src h)[di]
  let p := (rows src h)[pi]
  let area := field p
  let ⟨distinct⟩ ← demand (di ≠ pi) "shared DYNAMIC and string section"
  let ⟨dk⟩ ← demand (d.type = Layout.ShType.SHT_DYNAMIC) "DYNAMIC section kind"
  let ⟨pk⟩ ← demand (p.type = Layout.ShType.SHT_STRTAB) "string section kind"
  let ⟨valid⟩ ← demand (Licensed src ws []) "inconsistent planned writes"
  let ⟨coverage⟩ ← demand (∀ k : Fin (rows src h).size, (rows src h)[k.val].type ≠ Layout.ShType.SHT_NOBITS →
    if ws.any (fun w => (field (rows src h)[k.val]).overlaps w.1)
    then (field (rows src h)[k.val]).pos+(field (rows src h)[k.val]).len ≤ src.size
    else Licensed src ws [field (rows src h)[k.val]]) "original section coverage"
  let ⟨entries⟩ ← demand (∀ i : Fin (d.size.val/16), EntryResource src ws (d.offset.val+i.val*16) force) "DYNAMIC tag or VALUE license"
  let ⟨others⟩ ← demand (∀ k : Fin (rows src h).size, k.val ≠ di → k.val ≠ pi →
    Licensed src ws [field (rows src h)[k.val]]) "unrelated original section changed"
  let ⟨geometry⟩ ← demand (lo+width ≤ area.len ∧ area.pos+area.len ≤ src.size ∧ n < width) "original slice geometry"
  let ⟨headKeep⟩ ← demand (Licensed src ws [⟨area.pos,lo⟩]) "pool prefix changed"
  let ⟨postKeep⟩ ← demand (Licensed src ws [⟨area.pos+lo+width,area.len-(lo+width)⟩]) "pool suffix changed"
  let ⟨tailWrite⟩ ← demand ((Span.mk (area.pos+lo) width,
    rewritePathRange ((Span.mk (area.pos+lo) width).bytes src) 0 n text) ∈ ws) "missing source slice assignment"
  have res : Resource src ws h := by
    intro sh mem
    obtain ⟨k,hk,eq⟩ := Array.getElem_of_mem mem
    exact eq ▸ coverage ⟨k,hk⟩
  have pool := slice_splice valid area lo width n text geometry.1 geometry.2.1 geometry.2.2 headKeep postKeep tailWrite
  return ⟨res,db,pb,dk,pk,canonical valid res di pi db pb distinct dk pk
    (fun i hi => entries ⟨i,hi⟩) (fun k hk a b => others ⟨k,hk⟩ a b) pool⟩
def qualifyCanonical (src : ByteArray) (ws : Words) (h : ElfHeader) (di pi lo width n : Nat) (text : ByteArray) (force : Bool) :=
  (canonicalResources src ws h di pi lo width n text force).map (fun q => PLift.up q.down.2)
end OriginalComparison.ModeImage
#print axioms OriginalComparison.ModeImage.qualifyCanonical
