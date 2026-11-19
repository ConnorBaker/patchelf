import NativeWord64
import SourceStage
import Reparse

namespace Patchelf.Research.TypedTables
open Elf ClassView SourceStage ProductionInsertion

/-- Last value requested at exactly this wire field, independently of its old bytes. -/
def lastWord (xs : List Assignment) (q : Span) : Option Nat :=
  xs.foldl (fun n a => if a.span.pos = q.pos ∧ a.span.len = q.len then some a.value else n) none

private theorem evaluate (src : ByteArray) (f : Format) (xs : List Assignment) (q : Span) :
    readEdits src f xs q = (lastWord xs q).getD (f.read src q.pos q.len) := by
  let a := f.read src q.pos q.len
  have go (ys : List Assignment) (v : Option Nat) :
      ys.foldl (fun n z => if z.span.pos = q.pos ∧ z.span.len = q.len then z.value else n) (v.getD a) =
      (ys.foldl (fun n z => if z.span.pos = q.pos ∧ z.span.len = q.len then some z.value else n) v).getD a := by
    induction ys generalizing v with
    | nil => rfl
    | cons z ys ih => simp only [List.foldl_cons]; split
                      · exact ih (some z.value)
                      · exact ih v
  exact go xs none

/-- All nine writes either cover the whole query or miss it. The later pool copy misses it. -/
def FieldRoom (xs : List Assignment) (copy q : Span) (value : Option Nat) : Prop :=
  (∀ a ∈ xs, compatible a q) ∧ Apart copy q ∧ lastWord xs q = value

abbrev native : Format := ⟨true,false⟩

def phValue (p : PathPlacement) (j k : Nat) : Option Nat :=
  if j = p.load ∧ (k = 32 ∨ k = 40) then some p.loadSize else none

def shValue (p : PathPlacement) (j k : Nat) : Option Nat :=
  if j ≠ p.ds then none else
  if k = 16 then some p.addr else if k = 24 then some p.off else if k = 32 then some p.poolSize else none

def ph32 : List Nat := [0,4]
def ph64 : List Nat := [8,16,24,32,40,48]
def sh32 : List Nat := [0,4,40,44]
def sh64 : List Nat := [8,16,24,32,48,56]

structure SourceTables (v : View) (p : PathPlacement) (src payload : ByteArray) (h : ElfHeader) : Prop where
  nativeFormat : v.format = native
  header : Parse.parseHeader src = .ok h
  fits : p.off + payload.size ≤ src.size
  headerEdits : ∀ a ∈ p.assignments v, Apart a.span ⟨0,64⟩
  headerCopy : Apart ⟨p.off,payload.size⟩ ⟨0,64⟩
  program : ∀ j < h.phnum.toNat, ∀ (k w : Nat), (w=4 ∧ k ∈ ph32) ∨ (w=8 ∧ k ∈ ph64) →
    FieldRoom (p.assignments v) ⟨p.off,payload.size⟩ ⟨h.phoff.val+j*56+k,w⟩ (phValue p j k)
  sectionFields : ∀ j < h.shnum.toNat, ∀ (k w : Nat), (w=4 ∧ k ∈ sh32) ∨ (w=8 ∧ k ∈ sh64) →
    FieldRoom (p.assignments v) ⟨p.off,payload.size⟩ ⟨h.shoff.val+j*64+k,w⟩ (shValue p j k)

private theorem scalar_after_copy {f : Format} {xs : List Assignment} {src mid payload : ByteArray}
    (size : mid.size = src.size) (fit : off+payload.size ≤ src.size)
    (fields : ∀ q, (∀ z ∈ xs, compatible z q) → f.read mid q.pos q.len = readEdits src f xs q)
    (room : FieldRoom xs ⟨off,payload.size⟩ q v) :
    f.read (copyPool payload mid off) q.pos q.len = v.getD (f.read src q.pos q.len) := by
  obtain ⟨ok,sep,last⟩ := room
  rw [read_frame f _ mid q.pos q.len ?_,fields q ok,evaluate,last]
  intro j hj
  apply copy_frame _ _ _ _ (size ▸ fit)
  change off+payload.size ≤ q.pos ∨ q.pos+q.len ≤ off at sep
  omega

private theorem header_after_copy {src mid payload : ByteArray} {p : PathPlacement} {v : View}
    (h : SourceTables v p src payload header) (sz : mid.size = src.size)
    (bytes : ∀ j, (∀ a ∈ p.assignments v, j < a.span.pos ∨ a.span.pos+a.span.len ≤ j) →
      mid[j]? = src[j]?) : Parse.parseHeader (copyPool payload mid p.off) = .ok header := by
  let dst := copyPool payload mid p.off
  have copyFit : p.off + payload.size ≤ mid.size := sz ▸ h.fits
  have outSize : dst.size = src.size := (copy_size _ _ _ copyFit).trans sz
  have frame : ProductionRemoval.SlotFrame src dst 64 src.size := by
    refine ⟨outSize,?_⟩
    intro j hj outside
    have small : j < 64 := by omega
    have hc := h.headerCopy
    change p.off+payload.size ≤ 0 ∨ 64 ≤ p.off at hc
    have e := (copy_frame payload mid p.off j copyFit (by omega)).trans (bytes j (by
      intro a ha
      have sep := h.headerEdits a ha
      change a.span.pos+a.span.len ≤ 0 ∨ 64 ≤ a.span.pos at sep
      omega))
    have inside : j < dst.size := outSize ▸ hj
    change dst[j]? = src[j]? at e
    rw [getElem?_pos dst j inside,getElem?_pos src j hj] at e
    simpa only [Reader.readU8_eq_getElem dst j inside,Reader.readU8_eq_getElem src j hj]
      using Option.some.inj e
  exact (frame.parseHeader (Or.inl (by decide))).trans h.header

def phAfter (p : PathPlacement) (j : Nat) (s : ProgramHeader) : ProgramHeader :=
  if j = p.load then {s with filesz := ⟨p.loadSize⟩, memsz := ⟨p.loadSize⟩} else s

def shAfter (p : PathPlacement) (j : Nat) (s : SectionHeader) : SectionHeader :=
  if j = p.ds then {s with addr := ⟨p.addr⟩, offset := ⟨p.off⟩, size := ⟨p.poolSize⟩} else s

private theorem decodeProgram (p : PathPlacement) (j base : Nat) (src out : ByteArray)
    (small : ∀ k ∈ ph32, Reader.readU32 out (base+k) = Reader.readU32 src (base+k))
    (wide : ∀ k ∈ ph64, (Reader.readU64 out (base+k)).toNat =
      (phValue p j k).getD (Reader.readU64 src (base+k)).toNat) :
    Decode.decodePhdr out base = phAfter p j (Decode.decodePhdr src base) := by
  by_cases own : j = p.load <;>
    simp [Decode.decodePhdr,phAfter,own,small 4 (by decide),
      wide 8 (by decide),wide 16 (by decide),wide 24 (by decide),wide 32 (by decide),
      wide 40 (by decide),wide 48 (by decide),phValue] <;> exact small 0 (by decide)

private theorem decodeSection (p : PathPlacement) (j base : Nat) (src out : ByteArray)
    (small : ∀ k ∈ sh32, Reader.readU32 out (base+k) = Reader.readU32 src (base+k))
    (wide : ∀ k ∈ sh64, (Reader.readU64 out (base+k)).toNat =
      (shValue p j k).getD (Reader.readU64 src (base+k)).toNat) :
    Decode.decodeShdr out base = shAfter p j (Decode.decodeShdr src base) := by
  have flags : Reader.readU64 out (base+8) = Reader.readU64 src (base+8) := by
    apply UInt64.toNat_inj.mp
    by_cases own : j = p.ds <;> simpa [shValue,own] using wide 8 (by decide)
  by_cases own : j = p.ds <;>
    simp [Decode.decodeShdr,shAfter,own,flags,small 4 (by decide),
      small 40 (by decide),small 44 (by decide),wide 16 (by decide),wide 24 (by decide),
      wide 32 (by decide),wide 48 (by decide),wide 56 (by decide),shValue] <;> exact small 0 (by decide)

structure Tables (p : PathPlacement) (src dst : ByteArray) (h : ElfHeader) : Prop where
  header : Parse.parseHeader dst = .ok h
  programs : Decode.decodePhdrs dst h.phoff.val h.phnum.toNat =
    (Decode.decodePhdrs src h.phoff.val h.phnum.toNat).mapIdx (phAfter p)
  sections : Decode.decodeShdrs dst h.shoff.val h.shnum.toNat =
    (Decode.decodeShdrs src h.shoff.val h.shnum.toNat).mapIdx (shAfter p)

theorem Tables.shdr (t : Tables p src dst h) (j : Nat) (hj : j < h.shnum.toNat) :
    Decode.decodeShdr dst (h.shoff.val + j * 64) =
      shAfter p j (Decode.decodeShdr src (h.shoff.val + j * 64)) := by
  have point := congrArg (fun a : Array SectionHeader => a[j]?) t.sections
  have a : j < (Decode.decodeShdrs dst h.shoff.val h.shnum.toNat).size := by
    simpa only [Decode.decodeShdrs_size] using hj
  have b : j < ((Decode.decodeShdrs src h.shoff.val h.shnum.toNat).mapIdx (shAfter p)).size := by
    simpa only [Array.size_mapIdx, Decode.decodeShdrs_size] using hj
  change _[j]? = _[j]? at point
  rw [getElem?_pos (Decode.decodeShdrs dst h.shoff.val h.shnum.toNat) j a, getElem?_pos ((Decode.decodeShdrs src h.shoff.val h.shnum.toNat).mapIdx (shAfter p)) j b] at point
  simpa only [Array.getElem_mapIdx, Decode.decodeShdrs_getElem] using Option.some.inj point

theorem Tables.phdr (t : Tables p src dst h) (j : Nat) (hj : j < h.phnum.toNat) :
    Decode.decodePhdr dst (h.phoff.val + j * 56) =
      phAfter p j (Decode.decodePhdr src (h.phoff.val + j * 56)) := by
  have point := congrArg (fun a : Array ProgramHeader => a[j]?) t.programs
  have a : j < (Decode.decodePhdrs dst h.phoff.val h.phnum.toNat).size := by
    simpa only [Decode.decodePhdrs_size] using hj
  have b : j < ((Decode.decodePhdrs src h.phoff.val h.phnum.toNat).mapIdx (phAfter p)).size := by
    simpa only [Array.size_mapIdx, Decode.decodePhdrs_size] using hj
  change _[j]? = _[j]? at point
  rw [getElem?_pos (Decode.decodePhdrs dst h.phoff.val h.phnum.toNat) j a, getElem?_pos ((Decode.decodePhdrs src h.phoff.val h.phnum.toNat).mapIdx (phAfter p)) j b] at point
  simpa only [Array.getElem_mapIdx, Decode.decodePhdrs_getElem] using Option.some.inj point

/-- Actual write stage, actual pool copy, and all three initial typed parser reads. -/
theorem stage_tables (v : View) (p : PathPlacement) (src payload : ByteArray) (pool : ClassView.Section)
    (h : SourceTables v p src payload header) (free : FreeOwners v src p.ds)
    (fit : ∀ a ∈ p.assignments v, ClassWrites.Fits a.schema a.base src.size a.slot a.value) :
    ∃ mid, originalStage v src p pool payload = .ok mid ∧
      Tables p src (copyPool payload mid p.off) header := by
  obtain ⟨mid,run,size,fields,bytes⟩ := original_effect v src p pool payload free fit
  let dst := copyPool payload mid p.off
  have word (q : Span) (value : Option Nat)
      (room : FieldRoom (p.assignments v) ⟨p.off,payload.size⟩ q value) :
      native.read dst q.pos q.len = value.getD (native.read src q.pos q.len) := by
    rw [← h.nativeFormat]
    exact scalar_after_copy size h.fits fields room
  have word32 (pos : Nat) (room : FieldRoom (p.assignments v) ⟨p.off,payload.size⟩ ⟨pos,4⟩ none) :
      Reader.readU32 dst pos = Reader.readU32 src pos := by
    apply UInt32.toNat_inj.mp
    simpa only [Option.getD_none,read32] using word ⟨pos,4⟩ none room
  have word64 (pos : Nat) (value : Option Nat)
      (room : FieldRoom (p.assignments v) ⟨p.off,payload.size⟩ ⟨pos,8⟩ value) :
      (Reader.readU64 dst pos).toNat = value.getD (Reader.readU64 src pos).toNat := by
    simpa only [native,read64] using word ⟨pos,8⟩ value room
  refine ⟨mid,run,header_after_copy h size bytes,?_,?_⟩
  · apply Array.ext (by simp only [Array.size_mapIdx,Decode.decodePhdrs_size])
    intro j a b
    rw [Array.getElem_mapIdx,Decode.decodePhdrs_getElem,Decode.decodePhdrs_getElem]
    rw [Decode.decodePhdrs_size] at a
    apply decodeProgram
    · intro k hk
      apply word32
      have r := h.program j a k 4 (Or.inl ⟨rfl,hk⟩)
      simp [ph32] at hk
      rcases hk with rfl | rfl <;> simpa [phValue] using r
    · intro k hk
      exact word64 _ _ (h.program j a k 8 (Or.inr ⟨rfl,hk⟩))
  · apply Array.ext (by simp only [Array.size_mapIdx,Decode.decodeShdrs_size])
    intro j a b
    rw [Array.getElem_mapIdx,Decode.decodeShdrs_getElem,Decode.decodeShdrs_getElem]
    rw [Decode.decodeShdrs_size] at a
    apply decodeSection
    · intro k hk
      apply word32
      have r := h.sectionFields j a k 4 (Or.inl ⟨rfl,hk⟩)
      simp [sh32] at hk
      rcases hk with rfl | rfl | rfl | rfl <;> simpa [shValue] using r
    · intro k hk
      exact word64 _ _ (h.sectionFields j a k 8 (Or.inr ⟨rfl,hk⟩))

end Patchelf.Research.TypedTables
