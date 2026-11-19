import Field

/- Logical ABI segment bytes, not Linux page mapping or relocation execution.
Sources: gABI 4.2 (published 2025), §7.1 p_offset/p_vaddr/p_filesz/p_memsz,
§7.2 PT_LOAD: https://gabi.xinuos.com/v42/elf/07-pheader.html;
§8.3 d_ptr, DT_STRTAB, DT_STRSZ and DT_NEEDED offsets:
https://gabi.xinuos.com/v42/elf/08-dynamic.html .
SegmentView is a projection of the authoritative object's program headers,
not a second reader. An adapter must establish that projection separately.
Observations retain the selected segment: overlapping segments do not silently
acquire a made-up first/last-page precedence. Permissions are not modeled here. -/
namespace ElfDenotation

structure SegmentView where
  fileOffset : Nat
  virtualAddress : Nat
  fileSize : Nat
  memorySize : Nat
  deriving DecidableEq, Repr

/-- A bounded read of the SAME authoritative file bytes. No zero-padding EOF. -/
def fileByte (bytes : Bytes n) (i : Nat) : Option UInt8 :=
  if h : i < n then some (bytes ⟨i, h⟩) else none

namespace SegmentView

def WellFormed (s : SegmentView) (n : Nat) : Prop :=
  s.fileSize ≤ s.memorySize ∧ s.fileOffset + s.fileSize ≤ n

def computedOffset (s : SegmentView) (v : Nat) : Nat :=
  s.fileOffset + (v - s.virtualAddress)

def fileIndex (s : SegmentView) (v : Nat) : Option Nat :=
  if s.virtualAddress ≤ v ∧ v < s.virtualAddress + s.fileSize then
    some (s.computedOffset v) else none

/-- Before relocation, at linked virtual coordinates; no runtime load bias. -/
def byteAt (s : SegmentView) (bytes : Bytes n) (v : Nat) : Option UInt8 :=
  if s.virtualAddress ≤ v ∧ v < s.virtualAddress + s.memorySize then
    match s.fileIndex v with
    | some i => fileByte bytes i
    | none => some 0
  else none

theorem byteAt_file (s : SegmentView) (bytes : Bytes n)
    (valid : s.WellFormed n) (lo : s.virtualAddress ≤ v)
    (hi : v < s.virtualAddress + s.fileSize) :
    s.byteAt bytes v = fileByte bytes (s.computedOffset v) := by
  have mem : v < s.virtualAddress + s.memorySize := by have := valid.1; omega
  simp [byteAt, fileIndex, lo, hi, mem]

theorem byteAt_zeroFill (s : SegmentView) (bytes : Bytes n)
    (lo : s.virtualAddress + s.fileSize ≤ v)
    (hi : v < s.virtualAddress + s.memorySize) :
    s.byteAt bytes v = some 0 := by
  have base : s.virtualAddress ≤ v := by omega
  have notFile : ¬ v < s.virtualAddress + s.fileSize := by omega
  simp [byteAt, fileIndex, base, hi, notFile]

/-- Any old virtual alias whose mapped file byte is outside the write is framed. -/
theorem byteAt_frame (s : SegmentView) (before after : Bytes n)
    (writes : Nat → Prop)
    (frame : ∀ i : Fin n, ¬ writes i.val → before i = after i)
    (outside : ∀ i, s.fileIndex v = some i → ¬ writes i) :
    s.byteAt before v = s.byteAt after v := by
  unfold byteAt
  split
  next inside =>
    cases h : s.fileIndex v with
    | none => rfl
    | some i =>
      simp only
      unfold fileByte
      split
      next bound => exact congrArg some (frame ⟨i, bound⟩ (outside i h))
      next unbounded => rfl
  next notInside => rfl

end SegmentView

/-- All segment-labelled logical observations; aliasing is retained. -/
def loadedObservations (segments : Array SegmentView) (bytes : Bytes n) :=
  fun (segment : Fin segments.size) (v : Nat) => segments[segment].byteAt bytes v

/-- Unchanged headers plus file framing lifts to every unaffected load view. -/
theorem loadedObservations_frame (segments : Array SegmentView)
    (before after : Bytes n) (writes : Nat → Prop)
    (frame : ∀ i : Fin n, ¬ writes i.val → before i = after i)
    (outside : ∀ (segment : Fin segments.size) i,
      segments[segment].fileIndex v = some i → ¬ writes i) :
    (fun segment => loadedObservations segments before segment v) =
    (fun segment => loadedObservations segments after segment v) := by
  funext segment
  exact SegmentView.byteAt_frame _ before after writes frame (outside segment)

def fileStringBytes (bytes : Bytes n) (offset length : Nat) : List (Option UInt8) :=
  (List.range length).map fun i => fileByte bytes (offset + i)

def virtualStringBytes (s : SegmentView) (bytes : Bytes n)
    (address length : Nat) : List (Option UInt8) :=
  (List.range length).map fun i => s.byteAt bytes (address + i)

/-- Address arithmetic, not an assumed equality between independent string models. -/
theorem virtualStringBytes_eq_file (s : SegmentView) (bytes : Bytes n)
    (valid : s.WellFormed n) (lo : s.virtualAddress ≤ address)
    (hi : address + length ≤ s.virtualAddress + s.fileSize) :
    virtualStringBytes s bytes address length =
    fileStringBytes bytes (s.computedOffset address) length := by
  apply List.map_congr_left
  intro i member
  have index : i < length := List.mem_range.mp member
  have upper : address + i < s.virtualAddress + s.fileSize := by omega
  rw [s.byteAt_file bytes valid (by omega) upper]
  congr 1
  unfold SegmentView.computedOffset
  omega

/-- A genuine NUL-terminated string, including the first-NUL condition. -/
def CStringAt (bytes : Bytes n) (offset : Nat) (text : List UInt8) : Prop :=
  (∀ c ∈ text, c ≠ 0) ∧
  fileStringBytes bytes offset (text.length + 1) = text.map some ++ [some 0]

def VirtualCStringAt (s : SegmentView) (bytes : Bytes n)
    (address : Nat) (text : List UInt8) : Prop :=
  (∀ c ∈ text, c ≠ 0) ∧
  virtualStringBytes s bytes address (text.length + 1) = text.map some ++ [some 0]

/-- A DT_STRTAB address plus a string-table offset denotes the actual file string. -/
theorem virtualCStringAt_iff (s : SegmentView) (bytes : Bytes n)
    (valid : s.WellFormed n) (lo : s.virtualAddress ≤ address)
    (hi : address + text.length + 1 ≤ s.virtualAddress + s.fileSize) :
    VirtualCStringAt s bytes address text ↔
    CStringAt bytes (s.computedOffset address) text := by
  unfold VirtualCStringAt CStringAt
  rw [virtualStringBytes_eq_file s bytes valid lo (by omega)]

/-- Distinct virtual addresses/segments may alias the SAME string storage. -/
theorem virtualStringBytes_alias (a b : SegmentView) (bytes : Bytes n)
    (va : a.WellFormed n) (vb : b.WellFormed n)
    (alo : a.virtualAddress ≤ addressA) (blo : b.virtualAddress ≤ addressB)
    (ahi : addressA + length ≤ a.virtualAddress + a.fileSize)
    (bhi : addressB + length ≤ b.virtualAddress + b.fileSize)
    (sameOffset : a.computedOffset addressA = b.computedOffset addressB) :
    virtualStringBytes a bytes addressA length =
    virtualStringBytes b bytes addressB length := by
  rw [virtualStringBytes_eq_file a bytes va alo ahi,
    virtualStringBytes_eq_file b bytes vb blo bhi, sameOffset]

/-- Lift the existing field writer's physical frame to virtual aliases. -/
theorem byteAt_putBytes_frame (s : SegmentView) (f : Field n width)
    (bytes : Bytes n) (value : Fin width → UInt8)
    (outside : ∀ i, s.fileIndex v = some i →
      i < f.offset ∨ f.offset + width ≤ i) :
    s.byteAt (f.putBytes bytes value) v = s.byteAt bytes v := by
  apply SegmentView.byteAt_frame s _ bytes
    (fun i => f.offset ≤ i ∧ i < f.offset + width)
  · intro i notWritten
    exact f.putBytes_frame bytes value i (by omega)
  · intro i mapped inside
    have := outside i mapped
    omega

/-- A finite virtual byte view is related to the actual bounded file field. -/
def virtualFieldBytes (s : SegmentView) (bytes : Bytes n)
    (address width : Nat) : Fin width → Option UInt8 :=
  fun i => s.byteAt bytes (address + i.val)

theorem virtualFieldBytes_eq_field (s : SegmentView) (f : Field n width)
    (bytes : Bytes n) (valid : s.WellFormed n)
    (lo : s.virtualAddress ≤ address)
    (hi : address + width ≤ s.virtualAddress + s.fileSize)
    (mapped : s.computedOffset address = f.offset) :
    virtualFieldBytes s bytes address width = fun i => some (f.getBytes bytes i) := by
  funext i
  unfold virtualFieldBytes
  have upper : address + i.val < s.virtualAddress + s.fileSize := by
    have := i.isLt; omega
  rw [s.byteAt_file bytes valid (by omega) upper]
  have offset : s.computedOffset (address + i.val) = f.offset + i.val := by
    unfold SegmentView.computedOffset at mapped ⊢
    omega
  have bound : f.offset + i.val < n := by have := f.fits; have := i.isLt; omega
  simp [fileByte, offset, bound, Field.getBytes, Field.index]

/-- An actual write therefore changes the mapped virtual bytes to that value. -/
theorem virtualFieldBytes_putBytes (s : SegmentView) (f : Field n width)
    (bytes : Bytes n) (value : Fin width → UInt8) (valid : s.WellFormed n)
    (lo : s.virtualAddress ≤ address)
    (hi : address + width ≤ s.virtualAddress + s.fileSize)
    (mapped : s.computedOffset address = f.offset) :
    virtualFieldBytes s (f.putBytes bytes value) address width =
      fun i => some (value i) := by
  rw [virtualFieldBytes_eq_field s f _ valid lo hi mapped]
  rw [f.getBytes_putBytes]

end ElfDenotation
