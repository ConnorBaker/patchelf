import Point
import Patchelf.Elf.GrowEOF
import Patchelf.Elf.Encoder
open Patchelf Elf ClassView LoadTail

namespace ZeroForecast

/-- Elect the prewrite layout directly from its source-derived encoded headers.
The same class-indexed field names and table consumer interpret the wire image. -/
def plannedWorld (e : ElfFile) (mode : ProgramTableUse) := do
  let ph := writeArray ProgramHeader.write e.phdrs
  let sh := writeArray SectionHeader.write (e.sections.map toShdr)
  let p := fun f at_ => Format.field f ph f.program (at_ - e.header.phoff.val)
  let t := fun f at_ => Format.field f sh f.sectionTable (at_ - e.header.shoff.val)
  let v ← viewTables (ElfHeader.write e.header) (encodedFileSize e) p t
  let some [(layers,origin)] := (← activeWorlds v (fun i => p v.format (v.phBase i)) mode).lookup 4096
    | throw "no unique 4 KiB activation"
  return (v,layers,origin)

/-- File-backed demands consult the existing encoder's assignment fold.
Zero-backed demands have no dependency on prospective file data. -/
def planPoint (e : ElfFile) (layers : List LoadPages) (x : Nat) : Except String UInt8 := do
  let position ← initialOffset layers (encodedFileSize e) x
  return (position.map (encodedByte e)).getD 0

theorem point_eq (e : ElfFile) (layers : List LoadPages) (x : Nat) :
    point (encodeBody e) layers x = planPoint e layers x := by
  unfold point planPoint
  rw [encodeBody_size_eq]
  cases found : initialOffset layers (encodedFileSize e) x with
  | error _ => rfl
  | ok off =>
    cases off with
    | none => rfl
    | some i =>
      simp only [bind,Except.bind,pure,Except.pure,Option.bind_some,Option.map_some,Option.getD_some,Except.ok.injEq]
      change ((encodeBody e)[i]?).getD 0 = encodedByte e i
      rw [← readU8_encodeBody]
      simp [Reader.readU8, getElem?_def]
      split <;> rfl

/-- This sufficient criterion uses the highest-priority layer hitting the
interval. It works on the original geometry and the proposed geometry for
any file data, even when another program reuses the former physical bytes. -/
theorem clears (v : View) (b : ByteArray) (layers : List LoadPages) (s : Span)
    (fits : s.pos+s.len ≤ 256^v.format.word)
    (winner : layers.reverse.find? (fun p => p.fileVA.overlaps s || p.zeroVA.overlaps s) = some owner)
    (readable : owner.readable=true) (lo : owner.zeroVA.pos≤s.pos)
    (hi : s.pos+s.len≤owner.zeroVA.pos+owner.zeroVA.len) :
    objectPayload v b layers s page = .ok (s.len,{}) := by
  simp only [objectPayload,need,fits,decide_true,reduceIte,
    bind,Except.bind,pure,Except.pure,winner,readable,lo,hi,Bool.and_self]

/-- A marked growth request can add zero *additional* forced sections. A
last LOAD with surplus memory then uses one of the two existing fresh layouts. -/
theorem surplus (e : ElfFile) (page : Option Nat) (mask : Array Bool) (shared : Bool)
    (index : lastPtLoadIdx e.phdrs = some i) (row : e.phdrs[i]? = some p)
    (more : (p.memsz == p.filesz) = false) :
    let stale := growthMask e (some mask)
    let align := growthAlignment page e
    let access : UInt32 :=
      if e.sections.zipIdx.any (fun (s,j) => stale[j]?.getD false && s.flags &&& 1 != 0) then 6 else 4
    growEOFWith page e (some mask) shared =
      if canAddFreshPtLoad e then freshLoadAt e stale (Layout.roundUp (currentFileEnd e) align)
        (Layout.roundUp (maxPtLoadVaddrEnd e.phdrs) align) align access none
      else freshTableAt e stale align access shared := by
  simp [growEOFWith,index,row,more]

/-- Successful prewrite comparison on the source-elected intervals. -/
def projections (src : ByteArray) (e : ElfFile) (mode : ProgramTableUse) := do
  let (v,old,_) ← world src mode 4096
  let (_,next,_) ← plannedWorld e mode
  let xs := (intervals v src).flatMap fun (s : Span) => (List.range s.len).map (s.pos + ·)
  return (← xs.mapM (point src old), ← xs.mapM (planPoint e next))

def qualifies (src : ByteArray) (e : ElfFile) : Except String Bool :=
  [ProgramTableUse.linuxMain,.glibcOpened].allM fun mode => do
    let (a,b) ← projections src e mode
    return a == b

end ZeroForecast
