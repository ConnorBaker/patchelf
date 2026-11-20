import OwnerReady
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.Encoder Patchelf.Elf.Writer VersionSupport
namespace Patchelf.Research.FreshPath
open MappedWire
private instance (src : ByteArray) (t : ElfFile) (q : Span) (i : Fin t.sections.size) :
    Decidable (PayloadBacking src t q i) := by
  if hchosen : (t.sections.findIdx? fun s => s.type != Layout.ShType.SHT_NULL &&
      s.type != Layout.ShType.SHT_NOBITS && s.offset.val == q.pos && s.encodedSize == q.len) = some i.val then
    if hactive : t.sections[i].type ≠ Layout.ShType.SHT_NOBITS ∧ t.sections[i].type ≠ Layout.ShType.SHT_NULL then
      if hapart : ∀ j : Fin t.sections.size, i.val ≠ j.val →
          let s := t.sections[i]; let other := t.sections[j]
          other.type = Layout.ShType.SHT_NOBITS ∨ other.type = Layout.ShType.SHT_NULL ∨
            IntervalDisjoint other.offset.val (other.offset.val+other.encodedSize) s.offset.val (s.offset.val+s.encodedSize) then
        if hextent : q.pos = t.sections[i].offset.val ∧ q.len = t.sections[i].encodedSize then
          if hbytes : t.sections[i].writeContent = q.bytes src then
            exact isTrue ⟨hchosen,hactive,hapart,hextent,hbytes⟩
          else exact isFalse fun h => hbytes h.bytes
        else exact isFalse fun h => hextent h.extent
      else exact isFalse fun h => hapart h.apart
    else exact isFalse fun h => hactive h.active
  else exact isFalse fun h => hchosen h.chosen
def readOwner (src : ByteArray) (s t : ElfFile) (old v : View) (as : List RuntimeNoteArea) :
    Except String (PLift (view src = .ok old → OwnerShape src s t old v as)) := do
  let ⟨areas,ar⟩ ← StoredNeeded.marked (runtimeNoteAreas old src.size (fun i => old.format.field src old.format.program (old.phBase i)))
  let ⟨arEq⟩ ← demand (areas = as) "prepared NOTE areas"
  let ⟨noName⟩ ← demand (s.findIdxByName ResolutionCache.sectionName.toUTF8 = none) "named cache"
  let ⟨names⟩ ← demand (t.shstrtab = s.shstrtab) "name table"
  let ⟨count⟩ ← demand (t.sections.size = s.sections.size) "section count"
  let ⟨indices⟩ ← demand (∀ i : Fin t.sections.size, t.sections[i].name = (s.sections[i.val]'(count ▸ i.isLt)).name) "indices"
  let ⟨format⟩ ← demand (v.format = old.format) "format"
  let ⟨notes,read⟩ ← StoredNeeded.marked (RuntimeNoteArea.readAll old.format src as)
  let ⟨nil⟩ ← demand (notes = []) "original cache absent"
  let ⟨selected,back⟩ ← StoredNeeded.marked (runtimeNoteAreas v (encodedFileSize t) (ph v (phtWire t)))
  let ⟨same⟩ ← demand (selected = as) "areas"
  let ⟨support⟩ ← demand (∀ a ∈ as, ∃ i, PayloadBacking src t a.area i) "local backing"
  return ⟨fun original => ⟨noName,names,count,indices,original,format,ar.trans (congrArg Except.ok arEq),
    read.trans (congrArg Except.ok nil),back.trans (congrArg Except.ok same),support⟩⟩

def readHeaderShape (t : ElfFile) : Except String {v : View // HeaderShape t v} := do
  let ⟨v,projection⟩ ← StoredNeeded.marked (MovedHeaders.projected t)
  let little : Format := ⟨true,false⟩
  let ⟨fmt,rf⟩ ← StoredNeeded.marked (identify t.header.write)
  let ⟨proper⟩ ← demand (fmt = little) "elf64 header"
  let get := little.field t.header.write little.header 0
  let ⟨fields⟩ ← demand (get .phoff = t.header.phoff.val ∧ get .shoff = t.header.shoff.val ∧
    get .phnum = t.phdrs.size ∧ get .shnum = t.sections.size ∧ get .phentsize = Layout.phdrSize ∧
    get .shentsize = Layout.shdrSize) "header fields"
  let ⟨base⟩ ← demand (v.pht = ⟨t.header.phoff.val,t.phdrs.size*Layout.phdrSize⟩) "PHT origin"
  let ⟨width⟩ ← demand (v.segments.size*v.format.program.size ≤ v.pht.len) "PHT width"
  return ⟨v,⟨⟨rf.trans (congrArg Except.ok proper),fields⟩,projection,base,width⟩⟩

def readEncoding (t : ElfFile) : Except String (PLift (t.IsValid ∧ t.dynStrszCoherent ∧ EncodePreconditions t)) := do
  let ⟨valid⟩ ← demand t.IsValid "validity"
  let ⟨coh⟩ ← demand t.dynStrszCoherent "STRSZ"
  let ⟨apart⟩ ← demand t.spliceRegionsDisjoint "layout"
  let ⟨pre⟩ ← MovedParse.encoding? t (syncDtStrszInFile_eq_id t coh) apart
  return ⟨valid,coh,pre⟩
end Patchelf.Research.FreshPath
