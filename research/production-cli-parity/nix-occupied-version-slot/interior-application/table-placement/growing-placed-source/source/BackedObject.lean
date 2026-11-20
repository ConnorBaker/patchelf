import SectionCopy
open Patchelf.Elf ClassView Encoder
open FixedOrigin.Version Patchelf.Research.MappedWire
namespace FixedOrigin.Objects

structure SectionResource (src : ByteArray) (t : ElfFile) (a b : Span) where
  old : Span
  fresh : Span
  data : ByteArray
  window : SectionWindow t fresh data
  source : old.bytes src = data
  offset : Nat
  width : Nat
  left : offset+width ≤ old.len
  right : offset+width ≤ fresh.len
  oldSlice : a = ⟨old.pos+offset,width⟩
  newSlice : b = ⟨fresh.pos+offset,width⟩

abbrev OwnerCallback (src : ByteArray) (t : ElfFile) :=
  (old : Span) → (i : Fin t.sections.size) → Except String
    (PLift (old.bytes src = t.sections[i].writeContent))

 def sectionResource (src : ByteArray) (t : ElfFile) (v : View) (a b : Span)
    (ownerCopy : OwnerCallback src t := sectionCopy src t) :
    Except String (SectionResource src t a b) := do
  let some owner := v.sections.toList.find? (fun s => s.file.pos ≤ a.pos && a.pos+a.len ≤ s.file.pos+s.file.len)
    | throw "no original section owner"
  let some i := (List.finRange t.sections.size).find? (fun i =>
    t.sections[i].offset.val ≤ b.pos && b.pos+b.len ≤ t.sections[i].offset.val+t.sections[i].encodedSize)
    | throw "no planned section owner"
  let sec := t.sections[i]
  let old := owner.file
  let fresh : Span := ⟨sec.offset.val,sec.encodedSize⟩
  let offset := a.pos-old.pos
  let ⟨file⟩ ← ensure (sec.type ≠ Layout.ShType.SHT_NOBITS) "unbacked section"
  let ⟨active⟩ ← ensure (sec.type ≠ Layout.ShType.SHT_NULL) "inactive section"
  let ⟨same⟩ ← ownerCopy old i
  let ⟨left⟩ ← ensure (offset+a.len ≤ old.len) "original slice exceeds owner"
  let ⟨right⟩ ← ensure (offset+a.len ≤ fresh.len) "planned slice exceeds owner"
  let ⟨oldSlice⟩ ← ensure (a = ⟨old.pos+offset,a.len⟩) "original slice origin"
  let ⟨newSlice⟩ ← ensure (b = ⟨fresh.pos+offset,a.len⟩) "object displacement differs from owner"
  return ⟨old,fresh,sec.writeContent,⟨i,rfl,rfl,file,active⟩,same,
    offset,a.len,left,right,oldSlice,newSlice⟩

 theorem SectionResource.read (r : SectionResource src t a b)
    (target : r.fresh.bytes dst = r.data) : a.bytes src = b.bytes dst := by
  have h := (SectionCopy.mk (r.source.trans target.symm)).slice r.left r.right
  exact (congrArg (fun s : Span => s.bytes src) r.oldSlice).trans
    (h.trans (congrArg (fun s : Span => s.bytes dst) r.newSlice).symm)

 theorem single_backed (old new : View) (src dst : ByteArray)
    (left right : List LoadPages) (a b : ObjectLocation) (af bf : Span)
    (aFile : a.file = some af) (bFile : b.file = some bf)
    (ids : a.table = b.table ∧ a.symbol = b.symbol)
    (bytes : af.bytes src = bf.bytes dst) (width : af.len = bf.len)
    (aWidth : a.memory.len = af.len) (bWidth : b.memory.len = bf.len)
    (aZero : zeroShortcut left a.memory = false) (bZero : zeroShortcut right b.memory = false)
    (aOrigin : pageOrigin left a.memory = some af.pos)
    (bOrigin : pageOrigin right b.memory = some bf.pos)
    (aFit : af.pos+af.len ≤ src.size) (bFit : bf.pos+bf.len ≤ dst.size) :
    single old src left a = single new dst right b := by
  unfold single
  rw [payload_at_file old src left a.memory af aZero aOrigin aWidth aFit,
    payload_at_file new dst right b.memory bf bZero bOrigin bWidth bFit]
  simp only [aFile,bFile,Option.map_some,bytes,width,ids.1,ids.2]

end FixedOrigin.Objects
#print axioms FixedOrigin.Objects.single_backed
