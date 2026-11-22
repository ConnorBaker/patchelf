import LayoutInputs
import GrowingWords
import ImageTyped
import CaseRestore
open Patchelf Elf Encoder ClassView MappedPathSet StoredNeeded I386Image CLI FileTrailer
namespace TypedPlaced

/-- Ownership depends on typed program headers and the wire section headers. -/
def owned (elf : ElfFile) (sh : Array SectionHeader) : Ownership := Id.run do
  let h := elf.header
  let mut rs := addRange #[] 0 h.ehsize.toNat
  rs := addRange rs h.phoff.val (h.phnum.toNat*h.phentsize.toNat)
  rs := addRange rs h.shoff.val (h.shnum.toNat*h.shentsize.toNat)
  for s in sh do
    if s.type != Layout.ShType.SHT_NULL && s.type != Layout.ShType.SHT_NOBITS then
      rs := addRange rs s.offset.val s.size.val
  let endAt := rs.foldl (fun x r => max x r.stop) 0
  for p in elf.phdrs do
    if p.type != Layout.PhType.PT_NULL then rs := addRange rs p.offset.val p.filesz.val
  return ⟨rs,endAt,rs.foldl (fun x r => max x r.stop) endAt⟩

def projectedOwner (m : Moved.Image src) : PoolSource.E {o // ∃ pe, parse m.clean=.ok pe ∧ ownership m.clean pe.elf=o} := do
  let ⟨pe,h⟩ ← ImageTyped.acquire m
  let hdr := pe.elf.header
  let o := owned pe.elf (CleanTyped.rows m.file hdr)
  return ⟨o,by
    obtain ⟨h,eq,rows,parse⟩ := h
    refine ⟨pe,parse,?_⟩
    have header : hdr=h := by rw [show hdr=pe.elf.header by rfl,eq]; rfl
    unfold ownership
    change owned pe.elf (Decode.decodeShdrs m.clean hdr.shoff.val hdr.shnum.toNat) = o
    rw [header,rows]
    exact congrArg (owned pe.elf ∘ CleanTyped.rows m.file) header.symm⟩

/-- Enlarge the observation model with its original suffix without writing it into the staged body. -/
def extended (m : Moved.Image src) (r : Interval) (tail : ByteArray)
    (fit : r.start ≤ r.stop ∧ r.stop ≤ src.size ∧ r.stop ≤ m.base.size)
    (contained : ∀ w ∈ m.combinedWords, w.1.pos+w.2.size≤m.base.size) : Moved.Image src :=
  let bytes := src.extract r.start r.stop
  let area := Span.mk r.start (r.stop-r.start)
  ⟨m.before,m.base++tail,(src.copySlice r.start m.clean r.start area.len)++tail,
    (area,bytes)::m.combinedWords,m.original,by
      have len : bytes.size=r.stop-r.start := by simp [bytes,ByteArray.size_extract,Nat.min_eq_left fit.2.1]
      have size : m.clean.size=m.base.size := by rw [m.clean_eq,emit_size]
      have orig := ImageEncoding.moveByte src m.clean r ⟨fit.1,fit.2.1,size ▸ fit.2.2⟩
      change (src.copySlice r.start m.clean r.start (r.stop-r.start))++tail=_
      rw [orig,m.clean_eq]
      have inside : ∀ w ∈ (area,bytes)::m.combinedWords, w.1.pos+w.2.size≤m.base.size := by
        intro w hw
        rcases List.mem_cons.mp hw with rfl | rem
        · change r.start+bytes.size≤m.base.size;rw [len];omega
        · exact contained _ rem
      exact (ImageEncoding.appendWords ((area,bytes)::m.combinedWords) m.base tail inside).symm⟩
end TypedPlaced
