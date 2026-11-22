import PrefixOriginal
import NativeHeaderFrame
import DecodedFrame
import Patchelf.Elf.SourceInsertion.AssignedSlice
open Patchelf Elf CLI ClassView StoredNeeded EarlierRoot ModeVersions
namespace PrefixAdd
open Patchelf.Research.ProductionInsertion
private abbrev area (s : SectionHeader) : Span := ⟨s.offset.val,s.size.val⟩
private def oneSection (src : ByteArray) (ws : Words) (s : SectionHeader) : Elf.Section :=
  if s.type=Layout.ShType.SHT_NOBITS ∨ Licensed src ws [area s] then sectionFromShdr src s
  else if fit : (area s).pos+(area s).len≤src.size then
    let b := assignedWindow src ws (area s) fit
    {sectionFromShdr b {s with offset:=⟨0⟩} with offset:=s.offset}
  else sectionFromShdr src s
private theorem section_ok (src : ByteArray) (ws : Words) (s : SectionHeader)
    (fit : s.type ≠ Layout.ShType.SHT_NOBITS → (area s).pos+(area s).len≤src.size) :
    sectionFromShdr (emit src ws) s=oneSection src ws s := by
  unfold oneSection
  split
  · rename_i h
    have c := decodeSectionContent_frame (emit src ws) src s s rfl rfl (fun live =>
      emit_read (src:=src) (ws:=ws) (s:=area s) (reads:=[area s]) (h.resolve_left live) List.mem_cons_self)
    simp only [sectionFromShdr,c]
  · rename_i h
    have ok := fit (fun same => h (.inl same))
    rw [dif_pos ok]
    let b := assignedWindow src ws (area s) ok
    have eq : decodeSectionContent (emit src ws) s=decodeSectionContent b {s with offset:=⟨0⟩} := by
      apply decodeSectionContent_frame (emit src ws) b s {s with offset:=⟨0⟩} rfl rfl
      intro _
      change (area s).bytes (emit src ws)=b.extract 0 (0+s.size.val)
      rw [window_eq src ws _ ok,Nat.zero_add]
      have sz : b.size=s.size.val := Array.size_ofFn
      rw [←sz,ByteArray.extract_zero_size]
    simp only [sectionFromShdr,eq,b]
private def records (src : ByteArray) (ws : Words) (off n stride : Nat) (decode : ByteArray → Nat → α)
    (slice : ∀ b o, o+stride≤b.size → decode b o = decode (b.extract o (o+stride)) 0) :
    Except String {rs : Array α // rs=Array.ofFn (fun i : Fin n => decode (emit src ws) (off+i*stride))} := do
  let ⟨ok⟩ ← needProof (∀ i : Fin n, off+i.val*stride+stride≤src.size) "typed header row outside file"
  let row (i : Fin n) := assignedWindow src ws ⟨off+i.val*stride,stride⟩ (ok i)
  return ⟨Array.ofFn (fun i => decode (row i) 0),by
    congr 1;funext i
    rw [slice (emit src ws) (off+i.val*stride) (by simpa only [emit_size] using ok i)]
    exact congrArg (decode · 0) (window_eq src ws ⟨off+i.val*stride,stride⟩ (ok i)).symm⟩
structure Model (q : Offer src text) where
  h : ElfHeader
  ph : Array ProgramHeader
  sh : Array SectionHeader
  ss : Array Elf.Section
  header : Parse.parseHeader (emit src q.ws)=.ok h
  programs : Decode.decodePhdrs (emit src q.ws) h.phoff.val h.phnum.toNat=ph
  sections : sectionsFromShdrs (emit src q.ws) sh=ss
  headers : Decode.decodeShdrs (emit src q.ws) h.shoff.val h.shnum.toNat=sh
  image : parseImage (emit src q.ws)=.ok ⟨h,ph,ss⟩

def Model.elf (m : Model q) : ElfFile := ⟨m.h,m.ph,m.ss⟩

def typed (q : Offer src text) : Except String (Model q) := do
  let ⟨h,old⟩ ← marked ((Parse.parseHeader src).mapError parseErrorMessage)
  have hdr : Parse.parseHeader src=.ok h := by cases z : Parse.parseHeader src <;> simp_all [Except.mapError]
  let ⟨perm⟩ ← needProof (Licensed src q.ws [⟨0,64⟩]) "typed header origin changed"
  let ⟨p,ps⟩ ← records src q.ws h.phoff.val h.phnum.toNat 56 Decode.decodePhdr decodePhdr_eq_slice
  let ⟨s,ss⟩ ← records src q.ws h.shoff.val h.shnum.toNat 64 Decode.decodeShdr decodeShdr_eq_slice
  let ⟨supported⟩ ← needProof (∀ k ∈ s, k.type ≠ Layout.ShType.SHT_NOBITS →
    (area k).pos+(area k).len≤src.size) "typed declared content outside original file"
  have ph : Decode.decodePhdrs (emit src q.ws) h.phoff.val h.phnum.toNat=p := by
    rw [ps]; apply Array.ext (by simp); intros; simp only [Decode.decodePhdrs_getElem,Array.getElem_ofFn]
  have sh : Decode.decodeShdrs (emit src q.ws) h.shoff.val h.shnum.toNat=s := by
    rw [ss]; apply Array.ext (by simp); intros; simp only [Decode.decodeShdrs_getElem,Array.getElem_ofFn]
  have head := Parse.header_frame (emit_size (src:=src) (ws:=q.ws)) (emit_read perm List.mem_cons_self)
  have sections := Array.map_congr_left (fun a ha => section_ok src q.ws a (supported a ha))
  return ⟨h,p,s,s.map (oneSection src q.ws),head.trans hdr,ph,sections,sh,by
    simp only [parseImage,head,hdr,bind,Except.bind,pure,Except.pure,ph,sh,sectionsFromShdrs,sections]⟩
end PrefixAdd
