import RestoreNull
import DecodedFrame
open Patchelf Elf Research.ProductionInsertion
namespace Patchelf.Elf.Parse
attribute [local irreducible] Decode.decodeHeader

private abbrev Fits (size : Nat) (h : ElfHeader) :=
  h.phoff.val+h.phnum.toNat*56≤size ∧ h.shoff.val+h.shnum.toNat*64≤size ∧
    h.phentsize.toNat=56 ∧ h.shentsize.toNat=64 ∧ h.shstrndx.toNat<h.shnum.toNat

private theorem profileEq (old : parseHeader a=.ok h) (fits : 64≤b.size)
    (win : b.extract 0 64=a.extract 0 64) : parseHeader b=.ok h ↔ Fits b.size h := by
  obtain ⟨fa,m0,m1,m2,m3,cls,data,hdr⟩ := parseHeader_byte_facts a h old
  change 64 ≤ a.size at fa
  have ha : 0+64≤a.size := by omega
  have hb : 0+64≤b.size := by omega
  have bytes (k : Nat) (hk : k+1≤64) : Reader.readU8 b (0+k)=Reader.readU8 a (0+k) := by
    rw [readU8_extract_eq b 0 64 k hk hb,readU8_extract_eq a 0 64 k hk ha,win]
  have head : Decode.decodeHeader b 0 hb=h := by
    rw [hdr,decodeHeader_eq_slice,decodeHeader_eq_slice]; congr 1
  simp [parseHeader,Layout.ehdrSize,show ¬b.size<64 by omega,Decode.decodeIdent,
    bytes 0 (by decide),bytes 1 (by decide),bytes 2 (by decide),bytes 3 (by decide),
    bytes 4 (by decide),bytes 5 (by decide),head,Layout.EI_CLASS,Layout.EI_DATA,
    m0,m1,m2,m3,cls,data,Fits,Layout.phdrSize,Layout.shdrSize]
  grind

theorem header_ranges (old : parseHeader a=.ok h) :
    64≤a.size ∧ h.phoff.val+h.phnum.toNat*56≤a.size ∧ h.shoff.val+h.shnum.toNat*64≤a.size := by
  have fa := (parseHeader_byte_facts a h old).1
  have f := (profileEq old fa rfl).mp old
  exact ⟨fa,f.1,f.2.1⟩

theorem header_growth (old : parseHeader a=.ok h) (grows : a.size≤b.size)
    (win : b.extract 0 64=a.extract 0 64) : parseHeader b=.ok h := by
  have fa := (parseHeader_byte_facts a h old).1
  obtain ⟨p,s,rest⟩ := (profileEq old fa rfl).mp old
  exact (profileEq old (Nat.le_trans fa grows) win).mpr ⟨Nat.le_trans p grows,Nat.le_trans s grows,rest⟩

end Patchelf.Elf.Parse
namespace RestoreGrow
attribute [local irreducible] Decode.decodeShdrs Decode.decodePhdrs Decode.decodeHeader decodeSectionContent Parse.parseHeader
abbrev rows (b : ByteArray) (h : ElfHeader) := Decode.decodeShdrs b h.shoff.val h.shnum.toNat
abbrev programs (b : ByteArray) (h : ElfHeader) := Decode.decodePhdrs b h.phoff.val h.phnum.toNat
private abbrev model (b : ByteArray) (h : ElfHeader) := ElfFile.mk h (programs b h) (sectionsFromShdrs b (rows b h))

private theorem image_iff (im : parseImage b=.ok e) :
    validateBytes b=.ok () ↔ e.IsValid ∧ LoaderGeometry e ∧ DeclaredSupport b e := by
  by_cases v : e.IsValid
  · have parsed : parse b=.ok ⟨e,v⟩ := by simp only [parse,im,bind,Except.bind,dif_pos v,pure,Except.pure]
    simpa only [validateBytes,parsed] using validateImageSections_iff b e
  · cases p : parse b with
    | error _ => simp [validateBytes,p,v]
    | ok pe =>
      exfalso
      simp only [parse,im,bind,Except.bind,dif_neg v] at p
      repeat' first | split at p | contradiction

private theorem original (head : Parse.parseHeader b=.ok h) :
    validateBytes b=.ok () ↔ (model b h).IsValid ∧ LoaderGeometry (model b h) ∧ DeclaredSupport b (model b h) :=
  image_iff (by simp only [parseImage,head,bind,Except.bind,pure,Except.pure])

theorem preserve (old : validateBytes a=.ok ()) (head : Parse.parseHeader a=.ok h)
    (fresh : Parse.parseHeader b=.ok h) (size : a.size≤b.size)
    (ph : programs b h=programs a h) (sh : rows b h=rows a h)
    (same : ∀ r ∈ rows a h, r.type≠Layout.ShType.SHT_NULL → sectionFromShdr a r=sectionFromShdr b r) :
    validateBytes b=.ok () := by
  obtain ⟨v,g,back,ss,st⟩ := (original head).mp old
  apply (original fresh).mpr
  obtain ⟨vv,gg⟩ := RestoreNull.structural _ _ _ _ _ same ⟨v,g⟩
  unfold model
  rw [ph,sh]
  refine ⟨vv,gg,?_,?_,?_⟩
  · change DeclaredBacking b.size (rows b h)
    rw [sh]
    dsimp only [DeclaredBacking]
    intro i hi live data pos
    exact Nat.le_trans (back i hi live data pos) size
  · change declaredSectionsDisjoint (rows b h); rwa [sh]
  · change declaredTableDisjoint h (rows b h); rwa [sh]

theorem prefix_window (tail : ByteArray) (hi : p+n≤a.size) :
    (a++tail).extract p (p+n)=a.extract p (p+n) := by
  simp [ByteArray.extract_append,Nat.sub_eq_zero_of_le hi,Nat.sub_eq_zero_of_le (show p≤a.size by omega)]

theorem prefixTables (tail : ByteArray) (head : Parse.parseHeader a=.ok h) :
    programs (a++tail) h=programs a h ∧ rows (a++tail) h=rows a h := by
  obtain ⟨_,pr,sr⟩ := Parse.header_ranges head
  have grow : a.size≤(a++tail).size := by simp
  constructor
  · apply Array.ext
    · simp [programs]
    · intro i hi _
      have k : i<h.phnum.toNat := by simpa [programs] using hi
      unfold programs
      simp only [Decode.decodePhdrs_getElem]
      rw [decodePhdr_eq_slice _ _ (by omega),decodePhdr_eq_slice a _ (by omega),prefix_window _ (by omega)]
  · apply Array.ext
    · simp [rows]
    · intro i hi _
      have k : i<h.shnum.toNat := by simpa [rows] using hi
      unfold rows
      simp only [Decode.decodeShdrs_getElem]
      rw [decodeShdr_eq_slice _ _ (by omega),decodeShdr_eq_slice a _ (by omega),prefix_window _ (by omega)]

theorem valid_append (tail : ByteArray) (old : validateBytes a=.ok ()) : validateBytes (a++tail)=.ok () := by
  cases head : Parse.parseHeader a with
  | error _ => simp only [validateBytes,parse,parseImage,head,bind,Except.bind,reduceCtorEq] at old
  | ok h =>
    have backing := ((original head).mp old).2.2.1
    obtain ⟨ph,sh⟩ := prefixTables tail head
    have size : a.size≤(a++tail).size := by simp
    have win := prefix_window (p:=0) (n:=64) (a:=a) tail (Parse.header_ranges head).1
    apply preserve old head (Parse.header_growth head size win) size ph sh
    intro r mem live
    unfold sectionFromShdr
    congr 1
    apply decodeSectionContent_frame _ _ _ _ rfl rfl
    intro data
    by_cases zero : r.size.val=0
    · simp [Reader.readBytes,zero]
    · obtain ⟨i,hi,eq⟩ := Array.getElem_of_mem mem
      subst r
      exact (prefix_window tail (backing i hi live data zero)).symm
end RestoreGrow
#print axioms RestoreGrow.valid_append
