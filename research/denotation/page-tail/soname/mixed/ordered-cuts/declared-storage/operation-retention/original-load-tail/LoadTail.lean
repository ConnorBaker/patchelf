import Patchelf.Elf.ClassCacheNotes
import Patchelf.Elf.ClassObjects

open Patchelf.Elf Patchelf.Elf.ClassView
namespace LoadTail

/-- File PHT rows drive the initial mapping of this object. Interpreting
    an output uses the original virtual intervals but elects its own mapping. -/
def intervals (v : View) (b : ByteArray) : List Span := (List.range v.segments.size).filterMap fun i =>
  let p := v.format.field b v.format.program (v.phBase i)
  let file := p .fileSize
  let mem := p .memorySize
  if p .kind == 1 && file < mem then some ⟨p .address + file, mem - file⟩ else none

def world (b : ByteArray) (mode : ProgramTableUse) (page : Nat) := do
  let v ← view b
  let rows := fun i => v.format.field b v.format.program (v.phBase i)
  let ws ← activeWorlds v rows mode
  let some [(layers, pht)] := ws.lookup page | throw "expected one selected activation at this page"
  return (v, layers, pht)

/-- Sparse semantic values at the supplied absolute image-relative intervals.
    The runtime PHT file origin is diagnostic and is deliberately outside the value. -/
def observe (b : ByteArray) (spans : List Span) (mode : ProgramTableUse) (page : Nat) := do
  let (v, layers, _) ← world b mode page
  spans.mapM fun s => objectPayload v b layers s page

def agrees (src out : ByteArray) (mode : ProgramTableUse) (page : Nat) := do
  let spans := intervals (← view src) src
  return (← observe src spans mode page) == (← observe out spans mode page)

end LoadTail

namespace LoadTail
open Patchelf.Elf Patchelf.Elf.ClassView
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

/-- Success requires successful acquisitions of one common sparse value. -/
theorem agrees_iff {src out : ByteArray} {v : View} (read : view src = .ok v)
    (mode : ProgramTableUse) (page : Nat) :
    agrees src out mode page = .ok true ↔
      ∃ x, observe src (intervals v src) mode page = .ok x ∧
        observe out (intervals v src) mode page = .ok x := by
  unfold agrees
  simp only [read, bind, Except.bind]
  cases observe src (intervals v src) mode page <;>
    cases observe out (intervals v src) mode page <;>
    simp
  rename_i a b
  change (Except.ok (a == b) : Except String Bool) = .ok true ↔ _
  rw [Except.ok.injEq]
  exact beq_iff_eq.trans eq_comm

end LoadTail
