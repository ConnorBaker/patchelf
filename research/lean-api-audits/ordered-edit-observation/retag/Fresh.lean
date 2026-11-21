import Retag
import NativeHeaderFrame
import SectionFrame
open Patchelf Patchelf.Elf Patchelf.CLI
namespace OrderedRetag

/-- A source window has genuine backing and lies outside the eight-byte tag write. -/
def Away (src : ByteArray) (tag a k : Nat) : Prop :=
  a+k ≤ src.size ∧ (a+k ≤ tag ∨ tag+8 ≤ a)

theorem extract_frame (src : ByteArray) (pos a k : Nat) (fits : pos+8 ≤ src.size)
    (w : Away src pos a k) : (Encoder.splice src pos (Writer.writeU64 15)).extract a (a+k) =
      src.extract a (a+k) := by
  obtain ⟨bound,separate⟩ := w
  have sz : (Writer.writeU64 15).size = 8 := by simp
  apply ByteArray.ext
  apply Array.ext (by simp [ByteArray.size_data])
  intro j hj _
  have h : j < k := by simpa [ByteArray.size_data,ByteArray.size_extract,Nat.min_eq_left bound] using hj
  change ((Encoder.splice src pos (Writer.writeU64 15)).extract a (a+k))[j] = (src.extract a (a+k))[j]
  rw [ByteArray.getElem_extract,ByteArray.getElem_extract]
  have z := Reader.readU8_splice_disjoint src pos (Writer.writeU64 15) (by omega) (a+j) (by omega) (by omega)
  simpa [Reader.readU8, show a+j < src.size by omega] using z

private def image (bs : ByteArray) (h : ElfHeader) (ss : Array SectionHeader) : ElfFile :=
  ⟨h,Decode.decodePhdrs bs h.phoff.val h.phnum.toNat, sectionsFromShdrs bs ss⟩

private theorem owner (src : ByteArray) (h : ElfHeader) (ss : Array SectionHeader)
    (names : SectionHeader) (atNames : ss[h.shstrndx.toNat]? = some names)
    (kind : names.type = Layout.ShType.SHT_STRTAB) :
    (image src h ss).shstrtab = some (Decode.decodeStringTable src names.offset.val names.size.val) := by
  obtain ⟨bound,atNames⟩ := getElem?_eq_some_iff.mp atNames
  simp [ElfFile.shstrtab,image,sectionsFromShdrs,bound,atNames,sectionFromShdr,decodeSectionContent,kind, show Layout.ShType.SHT_STRTAB ≠ Layout.ShType.SHT_NOBITS by decide]

private theorem tableIndex (src : ByteArray) (h : ElfHeader) (ss : Array SectionHeader) :
    (image src h ss).dynamicIdx = ss.findIdx? (fun s => decide (s.type = Layout.ShType.SHT_DYNAMIC)) := by
  simp [ElfFile.dynamicIdx,ElfFile.findUniqueTypeIdx,ElfFile.firstIdxWhereIn,image,sectionsFromShdrs,Function.comp_def]

private theorem namedIndex (src : ByteArray) (h : ElfHeader) (ss : Array SectionHeader) (names : StringTable)
    (ns : (image src h ss).shstrtab = some names) :
    (image src h ss).dynstrIdx = ss.findIdx? (fun s =>
      match names.lookup s.name.toNat with | some b => decide (b = ".dynstr".toUTF8) | none => false) := by
  simp only [ElfFile.dynstrIdx,ElfFile.findIdxByName,ns]
  simp [ElfFile.firstIdxWhereIn,image,sectionsFromShdrs,
    Function.comp_def,sectionFromShdr]
  rfl

theorem whole (src : ByteArray) (h : ElfHeader) (ss : Array SectionHeader)
    (hd : Parse.parseHeader src = .ok h) (hs : Decode.decodeShdrs src h.shoff.val h.shnum.toNat = ss)
    (di pi i n : Nat) (tab names pool : SectionHeader)
    (whereDyn : ss.findIdx? (fun r => decide (r.type = Layout.ShType.SHT_DYNAMIC)) = some di)
    (atDyn : ss[di]? = some tab) (ty : tab.type = Layout.ShType.SHT_DYNAMIC)
    (atNames : ss[h.shstrndx.toNat]? = some names) (nt : names.type = Layout.ShType.SHT_STRTAB)
    (wherePool : ss.findIdx? (fun s =>
      match (Decode.decodeStringTable src names.offset.val names.size.val).lookup s.name.toNat with
      | some b => decide (b = ".dynstr".toUTF8) | none => false) = some pi)
    (atPool : ss[pi]? = some pool) (pt : pool.type = Layout.ShType.SHT_STRTAB)
    (hi : i<n) (room : n<tab.size.val/16) (fit : tab.offset.val+n*16+16 ≤ src.size)
    (live : ∀ j, j<n → (atRow src tab.offset.val j).tag ≠ .null)
    (stop : (atRow src tab.offset.val n).tag = .null)
    (header : Away src (tab.offset.val+i*16) 0 64)
    (headers : ∀ j : Fin h.shnum.toNat, Away src (tab.offset.val+i*16) (h.shoff.val+j.val*64) 64)
    (nameArea : Away src (tab.offset.val+i*16) names.offset.val names.size.val)
    (poolArea : Away src (tab.offset.val+i*16) pool.offset.val pool.size.val) :
    let out := Encoder.splice src (tab.offset.val+i*16) (Writer.writeU64 15)
    ∃ fresh, parseImage out = .ok fresh ∧ fresh.dynamicIdx = some di ∧ fresh.dynstrIdx = some pi ∧
      fresh.dynamic = some (((List.range n).map (afterRow src tab.offset.val i)).toArray.push
        (atRow src tab.offset.val n)) ∧ fresh.dynstr = some (Decode.decodeStringTable src pool.offset.val pool.size.val) := by
  let pos := tab.offset.val+i*16
  let out := Encoder.splice src pos (Writer.writeU64 15)
  have word : pos+8 ≤ src.size := by dsimp [pos]; omega
  have win := fun a k => extract_frame src pos a k word
  have size : out.size = src.size := Encoder.splice_size ..
  have hh : Parse.parseHeader out = .ok h := (Parse.header_frame size (win 0 64 header)).trans hd
  have sh : Decode.decodeShdrs out h.shoff.val h.shnum.toNat = ss :=
    (sectionFrame out src h fun j => ⟨by rw [size]; exact (headers j).1,(headers j).1,win _ _ (headers j)⟩).trans hs
  let fresh := image out h ss
  have str (s : SectionHeader) (w : Away src pos s.offset.val s.size.val) :
      Decode.decodeStringTable out s.offset.val s.size.val = Decode.decodeStringTable src s.offset.val s.size.val :=
    congrArg StringTable.mk (win _ _ w)
  have ns := (owner out h ss names atNames nt).trans (congrArg some (str names nameArea))
  have di' : fresh.dynamicIdx = some di := (tableIndex out h ss).trans whereDyn
  have pi' : fresh.dynstrIdx = some pi := (namedIndex out h ss _ ns).trans wherePool
  refine ⟨fresh, ?_, di', pi', ?_, ?_⟩
  · change parseImage out = .ok fresh
    unfold parseImage
    rw [hh]
    change Except.ok (ε:=ParseError) (image out h (Decode.decodeShdrs out h.shoff.val h.shnum.toNat)) = _
    rw [sh]
  · obtain ⟨bound,cell⟩ := getElem?_eq_some_iff.mp atDyn
    have rows := reopen src tab.offset.val i n (tab.size.val/16) hi room fit live stop
    simp only [ElfFile.dynamic,ElfFile.contentAt,di',Option.bind_some]
    simp [fresh,image,sectionsFromShdrs,bound,cell,
      sectionFromShdr,decodeSectionContent,ty,out,pos,Layout.dynEntrySize,rows,
      show Layout.ShType.SHT_DYNAMIC ≠ Layout.ShType.SHT_NOBITS by decide,
      show Layout.ShType.SHT_DYNAMIC ≠ Layout.ShType.SHT_STRTAB by decide]
  · obtain ⟨bound,cell⟩ := getElem?_eq_some_iff.mp atPool
    simp only [ElfFile.dynstr,ElfFile.contentAt,pi',Option.bind_some]
    simp [fresh,image,sectionsFromShdrs,bound,cell,
      sectionFromShdr,decodeSectionContent,pt,str pool poolArea,
      show Layout.ShType.SHT_STRTAB ≠ Layout.ShType.SHT_NOBITS by decide]

end OrderedRetag
