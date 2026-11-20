import Patchelf.Elf.RuntimePathStop
import Patchelf.Elf.ClassPathSlot
open Patchelf.Elf Patchelf.Elf.ClassView
open Patchelf.Elf.StoredNeeded
namespace OpaqueElection

structure Plan (src : ByteArray) where
  words : Words
  frame : List Span
  licensed : Licensed src words frame

theorem Plan.kept (p : Plan src) (h : s ∈ p.frame) :
    s.bytes (emit src p.words) = s.bytes src := emit_read p.licensed h

def propose (src : ByteArray) : Except String (Plan src) := do
  let r ← RuntimePathStop.read src
  let v := r.head.v
  let i ← uniqueIndex v.segments (·.kind == 0x60000042) "elected opaque byte"
  let some old := v.segments[i]? | throw "missing opaque byte"
  unless old.file.len == 1 && r.head.program i .memorySize == 1 do throw "not one byte"
  let p ← uniqueIndex v.segments (·.kind == 2) "runtime DYNAMIC"
  let base := r.head.program p .offset
  let stop := base+r.rows.length*v.format.dynamic.size
  unless base == old.file.pos && stop+1 ≤ base+r.head.program p .fileSize do
    throw "no source residual stop byte"
  let oldAddress := r.head.program p .address
  let alignment := r.head.program i .alignment
  unless r.head.program i .address == oldAddress &&
    r.head.program i .physicalAddress == oldAddress &&
    (alignment ≤ 1 || base % alignment == oldAddress % alignment) do
    throw "opaque coordinate profile differs"
  let addr := oldAddress+(stop-base)
  unless (← v.backing src addr 1) == (⟨stop,1⟩ : Span) do throw "different LOAD backing"
  let mut ws := r.words src
  for (slot,value) in [(Slot.offset,stop),(.address,addr),(.physicalAddress,addr)] do
    let field := v.format.program.locate slot (v.phBase i)
    ws := ws ++ [(field,encode v.format field.len value)]
  ws := ws ++ [(⟨stop,1⟩,old.file.bytes src)]
  let frame := [v.ehdr,v.sht,r.head.pool.file,r.runtimePool] ++
    (v.sections.toList.filter (fun s => s != r.head.dyn && s.kind != 8)).map (·.file) ++
    (v.segments.toList.zipIdx.filter (fun (s,j) => j != i &&
      ![1,2,0x6474e552].contains s.kind)).map (fun (s,_) => s.file)
  if license : Licensed src ws frame then return ⟨ws,frame,license⟩
  else throw "conflicting source ownership"

abbrev Meaning := List (Nat × Nat) × Array (Nat × ByteArray) ×
  Array (Nat × ByteArray) × Nat × Array (Nat × ByteArray)

def observe (src : ByteArray) : Except String Meaning := do
  let r ← RuntimePathStop.read src
  let i ← uniqueIndex r.head.v.segments (·.kind == 2) "runtime DYNAMIC"
  let payloads ← osPathPayloads src
  return (r.rows,r.linkedRefs,r.runtimeRefs,r.head.program i .address,
    payloads.map (fun (k,b) => (k,b.toByteArray)))

def requested (src : ByteArray) : Except String Meaning := do
  let (rs,linked,mapped,addr,payloads) ← observe src
  return (rs.filter DynamicRows.retained,linked,mapped,addr,payloads)

def realize (src : ByteArray) : Except String {out : ByteArray //
    observe out = requested src ∧ out.size = src.size} := do
  let plan ← propose src
  let out := emit src plan.words
  match hs : requested src with
  | .error e => throw e
  | .ok expected =>
    match ho : observe out with
    | .error e => throw e
    | .ok actual =>
      if h : actual = expected then
        return ⟨out,by rw [ho,h],emit_size⟩
      else throw "fresh elected interpretation differs"

theorem realize_effect (_ok : realize src = .ok out) :
    observe out.val = requested src ∧ out.val.size = src.size := out.property

theorem shifted_congruent {offset alignment address delta : Nat} (h : offset % alignment = address % alignment) :
    (offset+delta) % alignment = (address+delta) % alignment := by
  calc
    _ = (offset % alignment + delta % alignment) % alignment := Nat.add_mod ..
    _ = (address % alignment + delta % alignment) % alignment := by rw [h]
    _ = _ := (Nat.add_mod ..).symm

end OpaqueElection
