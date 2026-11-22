import Patchelf.Elf.ClassObjects
import Patchelf.Elf.ClassCacheNotes
open Patchelf.Elf Patchelf.Elf.ClassView

namespace Reached

/-- Address of the data load in this entry program, relative to the ELF image.
The four accepted AArch64 instructions are ADRP X1, LDRB W0,[X1,#imm12],
MOV X8,#93 and SVC #0. The GNU fixture has a non-wrapping address. -/
def decode (f : Format) (pc : Nat) (code : ByteArray) : Except String Nat := do
  let a := f.read code 0 4
  let l := f.read code 4 4
  need (code.size == 16 && a &&& 0x9f00001f == 0x90000001 &&
    l &&& 0xffc003ff == 0x39400020 && f.read code 8 4 == 0xd2800ba8 &&
    f.read code 12 4 == 0xd4000001) "unexpected entry program"
  let imm := ((a >>> 29) &&& 3) + (((a >>> 5) &&& 0x7ffff) <<< 2)
  let addr := Int.ofNat (pc/4096*4096) + (BitVec.ofNat 21 imm).toInt*4096 +
    Int.ofNat ((l >>> 10) &&& 0xfff)
  need (0 ≤ addr && addr < 2^64) "wrapping address"
  return addr.toNat

def headArea : Span := ⟨0,64⟩

def tableAreas (head : ByteArray) := Id.run do
  let f : Format := ⟨true,false⟩
  let read := f.field head f.header 0
  return (Span.mk (read .phoff) (read .phnum * read .phentsize),
          Span.mk (read .shoff) (read .shnum * read .shentsize))

/-- Every byte influencing layout comes from the current ELF's header or its
selected wire tables. Field decoding and LOADER election use the product code. -/
def fetch (size : Nat) (head ph sh : ByteArray) (mode : ProgramTableUse) :
    Except String (Format × Nat × Span × List LoadPages) := do
  let f ← identify head
  need (f.wide && !f.msb && f.field head f.header 0 .machine == 183) "expected AArch64 ELF64"
  let (pr,sr) := tableAreas head
  let program := fun (fmt : Format) (base : Nat) => fmt.field ph fmt.program (base-pr.pos)
  let sectionRow := fun (fmt : Format) (base : Nat) => fmt.field sh fmt.sectionTable (base-sr.pos)
  let v ← viewTables head size program sectionRow
  need (v.objType == 3) "expected ordinary DSO"
  let row := fun i => program f (v.phBase i)
  let some [(layers,origin)] := (← activeWorlds v row mode).lookup 4096
    | throw "expected one 4 KiB activation"
  need (origin == v.pht.pos) "alternate program table"
  let pc := f.field head f.header 0 .entry
  let some atFile := pageOrigin layers ⟨pc,16⟩ | throw "non-affine code"
  need ((List.range v.segments.size).any fun i =>
    row i .kind == 1 && row i .flags &&& 1 != 0 && row i .address ≤ pc &&
    pc+16 ≤ row i .address + row i .fileSize && atFile == row i .offset+pc-row i .address) "unbacked code"
  return (f,pc,⟨atFile,16⟩,layers)

def plan (b : ByteArray) (mode : ProgramTableUse) :=
  let h := headArea.bytes b
  let (p,s) := tableAreas h
  fetch b.size h (p.bytes b) (s.bytes b) mode

def site (b : ByteArray) (mode : ProgramTableUse) : Except String (Nat × Option Nat) := do
  let (f,pc,code,layers) ← plan b mode
  let address ← decode f pc (code.bytes b)
  return (address, ← initialOffset layers b.size address)

def value (b : ByteArray) : Option Nat → Option UInt8
  | none => some 0
  | some i => b.data[i]?

def observe (b : ByteArray) (mode : ProgramTableUse) : Except String (Nat × Option UInt8) := do
  let (va, pos) ← site b mode
  return (va, value b pos)

/-- A loader pair resolving to a single file word or to the same zero cannot
supply two different observable values by changing that word. -/
theorem shared (b : ByteArray) (p : Option Nat) {main opened : UInt8} (h : main ≠ opened) :
    ¬ (value b p = some main ∧ value b p = some opened) := by
  rintro ⟨a,c⟩
  exact h (Option.some.inj (a.symm.trans c))

theorem fileZero (b : ByteArray) (i : Nat) (h : i < b.size) (wanted : UInt8) :
    (value (b.set i wanted h) (some i), value (b.set i wanted h) none) = (some wanted,some 0) := by
  simp [value, ByteArray.data_set]

abbrev Outside (i : Nat) (s : Span) := i < s.pos ∨ s.pos+s.len ≤ i

private theorem size_set (b : ByteArray) (i : Nat) (h : i < b.size) (x : UInt8) :
    (b.set i x h).size = b.size := by
  change (b.data.set i x h).size = b.data.size
  simp only [Array.size_set]

private theorem bytes_set (b : ByteArray) (i : Nat) (h : i < b.size) (x : UInt8)
    (s : Span) (outside : Outside i s) : s.bytes (b.set i x h) = s.bytes b := by
  apply ByteArray.ext_getElem
  · simp [Span.bytes, ByteArray.size_extract,size_set]
  · intro j hj hk
    simp only [Span.bytes,ByteArray.getElem_extract]
    have lt : j < s.len := by
      change j < (b.extract s.pos (s.pos+s.len)).size at hk
      simp [ByteArray.size_extract] at hk
      omega
    have neq : s.pos+j ≠ i := by unfold Outside at outside; omega
    have hin : s.pos+j < b.data.size := by
      change j < (b.extract s.pos (s.pos+s.len)).size at hk
      simp [ByteArray.size_extract] at hk
      change s.pos+j < b.size
      omega
    change ((b.data.set i x _)[s.pos+j]'(by simpa using hin)) = b.data[s.pos+j]'hin
    simp [Array.getElem_set, Ne.symm neq]

/-- Original read support for this single positioned write. Roots and code
origins are calculated on the prewrite layout, independently for each mode. -/
structure Frame (b : ByteArray) (i : Nat) (mode : ProgramTableUse) : Prop where
  header : Outside i headArea
  ph : Outside i (tableAreas (headArea.bytes b)).1
  sh : Outside i (tableAreas (headArea.bytes b)).2
  code : ∀ f pc c ls, plan b mode = .ok (f,pc,c,ls) → Outside i c

theorem framed (b : ByteArray) (i : Nat) (h : i < b.size) (x : UInt8)
    (frame : Frame b i mode) : site (b.set i x h) mode = site b mode := by
  have root : plan (b.set i x h) mode = plan b mode := by
    simp only [plan,size_set,bytes_set b i h x _ frame.header,
      bytes_set b i h x _ frame.ph,bytes_set b i h x _ frame.sh]
  unfold site
  rw [root]
  cases hp : plan b mode with
  | error e => rfl
  | ok fs =>
    rcases fs with ⟨f,pc,c,ls⟩
    simp only [bind,Except.bind,bytes_set b i h x c (frame.code f pc c ls hp),size_set]

/-- Lift the constructive law through actual fresh elections on the completed
layout. All source and layout premises precede the write. The source supplies its desired main byte. -/
theorem repaired (src b : ByteArray) (i : Nat) (h : i < b.size) (wanted : UInt8)
    (va : Nat) (oldMain : observe src .linuxMain = .ok (va,some wanted))
    (oldOpened : observe src .glibcOpened = .ok (va,some 0))
    (fm : Frame b i .linuxMain) (fo : Frame b i .glibcOpened)
    (main : site b .linuxMain = .ok (va,some i))
    (opened : site b .glibcOpened = .ok (va,none)) :
    observe (b.set i wanted h) .linuxMain = observe src .linuxMain ∧
    observe (b.set i wanted h) .glibcOpened = observe src .glibcOpened := by
  rw [oldMain,oldOpened]
  constructor
  · unfold observe
    rw [framed b i h wanted fm,main]
    change Except.ok (va,value (b.set i wanted h) (some i)) = _
    rw [show value (b.set i wanted h) (some i) = some wanted from congrArg Prod.fst (fileZero b i h wanted)]
  · unfold observe
    rw [framed b i h wanted fo,opened]
    rfl

end Reached
