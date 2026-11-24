import Editor.Dynamic
import Frame
import Batteries.Tactic.OpenPrivate

open Editor Header
open private Image Row image nameIndex place tailPool? poolFields Image.placementReads Image.ss Image.ps Image.metadata Image.strtab Image.load Image.pool Image.pointer Image.length Row.operand from Editor.Dynamic

namespace ExistingLoad

/-- Physical ownership and eligible original page origins of an extension at fixed file and virtual starts. -/
structure Space (src : ByteArray) (ps ss : Array Entry) (metadata : List Area) (old load : Entry) (len : Nat) : Prop where
  loadKind : load.kind = 1
  readable : load.info &&& 4 ≠ 0
  inside : load.file.covers ⟨old.file.pos,len⟩
  address : load.va + (old.file.pos - load.file.pos) = old.va
  grows : old.file.stop < old.file.pos + len
  backed : old.file.pos + len ≤ src.size
  fileLimit : old.file.pos + len < (format src).limit
  addressLimit : old.va + len < (format src).limit
  aligned : old.va % max 1 old.alignment = 0
  free : let extra : Area := ⟨old.file.stop,old.file.pos+len-old.file.stop⟩
    let memory : Area := ⟨load.va+(extra.pos-load.file.pos),extra.len⟩
    (extra.bytes src).data.all (· == 0) ∧ metadata.all (!·.overlaps extra) ∧
    ss.all (fun s => if s.kind == 8 then !memory.overlaps ⟨s.va,s.extent⟩ else !s.file.overlaps extra) ∧
    ps.all (fun p => p.base == load.base || (!p.file.overlaps extra && !memory.overlaps ⟨p.va,p.extent⟩))
  owner : ps.find? (fun p => p.kind == 1 && p.info &&& 4 != 0 && p.file.covers old.file &&
    p.va+(old.file.pos-p.file.pos) == old.va) = some load
  pages : pageSizes.all fun page =>
    let original := compatible ps page && filePagesWith ps page (· == load.info) old.file.pos old.va old.file.len
    if original then filePagesWith ps page (· == load.info) old.file.pos old.va len else page != 4096


theorem Space.tail (h : Space src ps ss md old load len) :
    readableTail? src ps ss md old load len true limit true false true =
      some ⟨old.file.pos,old.va,⟨0,0⟩,[]⟩ := by
  obtain ⟨zero,tables,sections,programs⟩ := h.free
  have pages := h.pages
  have limit := h.fileLimit
  have cover := h.inside
  have grow := h.grows
  have address := h.address
  have addrLimit := h.addressLimit
  simp only [Area.covers,Area.stop,Bool.and_eq_true,decide_eq_true_eq] at cover
  change load.file.pos ≤ old.file.pos ∧ decide (old.file.pos+len ≤ load.file.pos+load.file.len) = true at cover
  obtain ⟨first,last⟩ := cover
  have bound := of_decide_eq_true last
  unfold Area.stop at grow
  have original : load.file.covers old.file := by
    have covered : old.file.stop ≤ load.file.stop := by unfold Area.stop; omega
    simp [Area.covers,first,covered]
  have nonempty : 0 < load.file.len := by omega
  have relative : old.file.pos+len-load.file.pos < (format src).limit := by omega
  have mapped : load.va+(old.file.pos+len-load.file.pos) ≤ (format src).limit := by omega
  simp [readableTail?,h.inside,h.loadKind,original,h.address,h.owner,nonempty,h.readable,
    h.grows,h.backed,Nat.le_of_lt h.fileLimit,relative,mapped,h.aligned,guard,bind,Option.bind]
  simp_all

def fields (v : Image) (src : ByteArray) (len : Nat) : Writes :=
  let f := format src
  [f.putWord (Image.strtab v).base (f.rowOffset false) (Image.strtab v).file.pos, f.putWord (Image.strtab v).base (f.rowAddress false) (Image.strtab v).va,
   f.putWord (Image.strtab v).base (f.rowSize false) len,f.putWord (Row.operand (Image.pointer v)) 0 (Image.strtab v).va,f.putWord (Row.operand (Image.length v)) 0 len]

def assignments (v : Image) (src pool : ByteArray) : Writes :=
  ((Image.strtab v).file.stop,pool.extract (Image.pool v).size pool.size) :: fields v src pool.size

theorem place_inside (v : Image) (src pool : ByteArray) (page : Option Nat) (memory : Dynamic.MemorySupport) (spans : List Area)
    (growth : pool.size ≠ (Image.pool v).size) (space : Space src (Image.ps v) (Image.ss v) (Image.metadata v) (Image.strtab v) (Image.load v) pool.size)
    (readers : Image.placementReads v src = .ok (memory,spans))
    (agree : preserves src spans (assignments v src pool)) :
    place v src pool page = .ok (assignments v src pool) := by
  have allocation : poolFields v src (Image.strtab v).file.pos (Image.strtab v).va pool.size = .ok (fields v src pool.size) := by
    simp [poolFields,fields,pure,Except.pure]
  have selected : tailPool? v src pool memory.ranges spans (Image.load v) true = some (assignments v src pool) := by
    simp [tailPool?,space.tail,Area.overlaps,space.fileLimit,space.addressLimit,allocation,assignments,
      guard,bind,Option.bind,Except.toOption]
  simp [place,growth,readers,selected,agree,bind,Except.bind,guard,pure,Except.pure]
end ExistingLoad
