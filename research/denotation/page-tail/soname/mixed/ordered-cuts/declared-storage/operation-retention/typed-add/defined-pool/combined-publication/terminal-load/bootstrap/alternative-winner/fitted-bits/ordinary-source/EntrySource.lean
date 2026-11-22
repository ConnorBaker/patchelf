import Patchelf.Elf.SourceInsertion.AssignedSlice
import EntryCore
import NoteMemoryView
open Patchelf Elf ClassView StoredNeeded
namespace EntryObservation

def programReads (v : View) := (List.range v.segments.size).flatMap fun i =>
  DormantFrame.slots.map (v.format.program.locate · (v.phBase i))

private theorem member (k : Slot) : k ∈ DormantFrame.slots := by cases k <;> simp [DormantFrame.slots]

private theorem active {v : View} {src : ByteArray} {ws : Words}
    (keep : Licensed src ws (programReads v)) :
    InitialLoadTail.activation v (emit src ws) .linuxMain = InitialLoadTail.activation v src .linuxMain := by
  have rows : (List.range v.segments.size).map (fun i => v.format.field (emit src ws) v.format.program (v.phBase i)) =
      (List.range v.segments.size).map (fun i => v.format.field src v.format.program (v.phBase i)) := by
    apply List.map_congr_left
    intro i hi
    funext k
    exact DormantFrame.read_licensed src ws _ keep _ (List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨k,member k,rfl⟩⟩) _
  simp only [InitialLoadTail.activation,activeWorlds,phtWorlds,rows,emit_size]

private theorem origin {v : View} (src : ByteArray) (ws : Words) (ls : List LoadPages) (a n : Nat) :
    v.runtimeOrigin (some ls) (emit src ws) a n = v.runtimeOrigin (some ls) src a n := by
  simp only [View.runtimeOrigin,emit_size]
  split <;> rfl

private theorem backed {v : View} {src : ByteArray} {ws : Words} {ls : List LoadPages} {a n : Nat} {p : Span}
    (found : v.runtimeOrigin (some ls) src a n = .ok p) :
    v.runtimeBytes (some ls) (emit src ws) a n = .ok (p.bytes (emit src ws)) := by
  simp [View.runtimeBytes,origin,found,pure,Except.pure]

/-- The original code determines this address and bit independently of placement hints. -/
def address (f : Format) (pc : Nat) (code : ByteArray) :=
  pc/4096*4096 + ((f.read code 4 4 >>> 10) &&& 4095)

def observedBit (f : Format) (code : ByteArray) := (f.read code 8 4 >>> 16) &&& 63

def instructions (f : Format) (code : ByteArray) :=
  let bit := observedBit f code
  let ins := f.read code 8 4
  f.read code 0 4 == 0x90000001 && f.read code 4 4 &&& 0xffc003ff == 0x39400020 &&
    bit < 8 && ins == 0x53000000 ||| (bit <<< 16) ||| (bit <<< 10) &&
    f.read code 12 4 == 0xd2800ba8 && f.read code 16 4 == 0xd4000001

/-- This profile demands contiguous source backing only for the instruction and operand windows. -/
structure Original (src : ByteArray) (ws : Words) where
  v : View
  ls : List LoadPages
  pht : Nat
  codeAt : Span
  p : Nat
  identified : identify src = .ok v.format
  metadata : Licensed src ws (DormantFrame.footprint src v.format)
  programs : Licensed src ws (programReads v)
  header : Licensed src ws [v.format.header.locate .entry 0, v.format.header.locate .machine 0]
  parsed : view src = .ok v
  arch : (v.format.wide && !v.format.msb && v.format.field src v.format.header 0 .machine == 183) = true
  activated : InitialLoadTail.activation v src .linuxMain = .ok (ls,pht)
  code : v.runtimeOrigin (some ls) src (v.format.field src v.format.header 0 .entry) 20 = .ok codeAt
  codeKeep : Licensed src ws [codeAt]
  insns : instructions v.format (codeAt.bytes src) = true
  operand : v.runtimeOrigin (some ls) src (address v.format (v.format.field src v.format.header 0 .entry) (codeAt.bytes src)) 1 = .ok ⟨p,1⟩
  room : p < src.size

def Original.value (r : Original src ws) :=
  r.v.format.read (ModeVersions.assignedWindow src ws ⟨r.p,1⟩ (by have := r.room; simp; omega)) 0 1

theorem sample_emit (r : Original src ws) :
    sample (emit src ws) = .ok (observedBit r.v.format (r.codeAt.bytes src),
      address r.v.format (r.v.format.field src r.v.format.header 0 .entry) (r.codeAt.bytes src), r.value) := by
  have machine := DormantFrame.read_licensed src ws _ r.header (r.v.format.header.locate .machine 0) (by simp) r.v.format
  have entry := DormantFrame.read_licensed src ws _ r.header (r.v.format.header.locate .entry 0) (by simp) r.v.format
  change r.v.format.field (emit src ws) r.v.format.header 0 .machine = r.v.format.field src r.v.format.header 0 .machine at machine
  change r.v.format.field (emit src ws) r.v.format.header 0 .entry = r.v.format.field src r.v.format.header 0 .entry at entry
  have readCode := (backed (ws := ws) r.code).trans (congrArg Except.ok (emit_read r.codeKeep (List.mem_singleton_self _)))
  have readByte := backed (ws := ws) r.operand
  unfold address at readByte
  have machineOK := r.arch
  have ins := r.insns
  unfold instructions observedBit at ins
  simp only [sample, DormantFrame.view_emit_footprint src ws r.v.format r.identified r.metadata,
    r.parsed,bind,Except.bind,machine,machineOK,need,if_true,pure,Except.pure,active r.programs,
    r.activated, entry,readCode,ins,address,readByte,ModeVersions.window_eq src ws ⟨r.p,1⟩ (by have := r.room; simp; omega), Original.value,observedBit]
end EntryObservation
#print axioms EntryObservation.sample_emit
