import BackedObject
import ObjectCertify
open Patchelf.Elf ClassView Encoder StoredNeeded
open FixedOrigin.Version Patchelf.Research.MappedWire
namespace FixedOrigin.Objects.Independent
structure Image (dst : ByteArray) (t : ElfFile) where
  window : ∀ {span data}, SectionWindow t span data → span.pos+span.len ≤ dst.size ∧ span.bytes dst = data

def encoded (m : PlannedView t) : Image (encodeBody t) t := ⟨fun w => w.exact m.coherent m.apart⟩
def filled (m : PlannedView t) (src : ByteArray) (r : FileTrailer.Interval)
    (ordered : r.start ≤ r.stop) (oldFit : r.stop ≤ src.size) (clear : Clear t r) :
    Image (src.copySlice r.start (encodeBody t) r.start (r.stop-r.start)) t :=
  ⟨fun w => restored_window m src r ordered oldFit clear w⟩

structure FilePair (src dst : ByteArray) (a b : ObjectLocation) where
  af : Span
  bf : Span
  aFile : a.file = some af
  bFile : b.file = some bf
  ids : a.table = b.table ∧ a.symbol = b.symbol
  bytes : af.bytes src = bf.bytes dst
  width : af.len = bf.len
  aFit : af.pos+af.len ≤ src.size
  bFit : bf.pos+bf.len ≤ dst.size

def filePair (src : ByteArray) (image : Image dst t) (v : View) (a b : ObjectLocation) (ownerCopy : OwnerCallback src t := sectionCopy src t) :
    Except String (FilePair src dst a b) := do
  let af ← match h : a.file with
    | none => throw "ordinary object lacks original file"
    | some f => pure (⟨f,h⟩ : {f // a.file = some f})
  let bf ← match h : b.file with
    | none => throw "ordinary object lacks planned file"
    | some f => pure (⟨f,h⟩ : {f // b.file = some f})
  let ⟨ids⟩ ← ensure (a.table = b.table ∧ a.symbol = b.symbol) "changed object identity"
  let resource ← sectionResource src t v af.val bf.val ownerCopy
  let ⟨fit⟩ ← ensure (af.val.pos+af.val.len ≤ src.size) "original object exceeds file"
  have target := image.window resource.window
  have bFit : bf.val.pos+bf.val.len ≤ dst.size := by
    have h := resource.right
    have e := resource.newSlice
    rw [e]
    dsimp
    omega
  have width : af.val.len = bf.val.len := by
    have x := congrArg Span.len resource.oldSlice
    have y := congrArg Span.len resource.newSlice
    exact x.trans y.symm
  return ⟨af.val,bf.val,af.property,bf.property,ids,resource.read target.2,width,fit,bFit⟩

def pair (src : ByteArray) (image : Image dst t) (old new : View)
    (left right : List LoadPages) (a b : ObjectLocation)
    (ownerCopy : OwnerCallback src t := sectionCopy src t) :
    Except String (PLift (single old src left a = single new dst right b)) := do
  let f ← filePair src image old a b ownerCopy
  let ⟨aw⟩ ← ensure (a.memory.len = f.af.len) "original object width"
  let ⟨bw⟩ ← ensure (b.memory.len = f.bf.len) "planned object width"
  let ⟨az⟩ ← ensure (zeroShortcut left a.memory = false) "zero-page object unsupported"
  let ⟨bz⟩ ← ensure (zeroShortcut right b.memory = false) "planned zero-page object unsupported"
  let ⟨ao⟩ ← ensure (pageOrigin left a.memory = some f.af.pos) "original affine object backing"
  let ⟨bo⟩ ← ensure (pageOrigin right b.memory = some f.bf.pos) "planned affine object backing"
  return ⟨single_backed old new src dst left right a b f.af f.bf f.aFile f.bFile
    f.ids f.bytes f.width aw bw az bz ao bo f.aFit f.bFit⟩
end FixedOrigin.Objects.Independent
#print axioms FixedOrigin.Objects.Independent.pair
