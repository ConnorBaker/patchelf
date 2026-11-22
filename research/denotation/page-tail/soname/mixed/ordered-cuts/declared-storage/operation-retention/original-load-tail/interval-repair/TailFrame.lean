import HeaderEnroll
import Point
import EmittedByte
open Patchelf Elf ClassView StoredNeeded LoadTail

namespace TailFrame

theorem world_frame (r : ModeVirtual.HeaderSource b ws) (mode : ProgramTableUse) (page : Nat) :
    world (emit b ws) mode page = world b mode page := by
  unfold world
  rw [ModeVirtual.view_same r,r.source]
  dsimp only [Bind.bind,Except.bind]
  have hr : (List.range r.model.segments.size).map
      (fun i => r.model.format.field (emit b ws) r.model.format.program (r.model.phBase i)) =
      (List.range r.model.segments.size).map
      (fun i => r.model.format.field b r.model.format.program (r.model.phBase i)) := by
    apply List.map_congr_left
    intro i hi
    exact r.programs r.source i (List.mem_range.mp hi)
  simp only [activeWorlds,phtWorlds,hr]

def prospect (b : ByteArray) (ws : Words) (ls : List LoadPages) (x : Nat) := do
  let pos ← initialOffset ls b.size x
  return (pos.bind (byteAt b ws)).getD 0

theorem point_frame (b : ByteArray) (ws : Words) (ls : List LoadPages) (x : Nat) :
    point (emit b ws) ls x = prospect b ws ls x := by
  simp only [point,prospect,emit_size,byteAt_emit]

def readAt (b : ByteArray) (mode : ProgramTableUse) (x : Nat) := do
  let (_,layers,_) ← world b mode 4096
  point b layers x

def sameByte : Except String UInt8 → Except String UInt8 → Bool
  | .ok x,.ok y => x == y
  | _,_ => false

private theorem equal_ok (h : sameByte a b = true) : ∃ k, a = .ok k ∧ b = .ok k := by
  cases a <;> cases b <;> simp_all [sameByte]

def kept (src out : ByteArray) (spans : List Span) (mode : ProgramTableUse) :=
  ∀ s ∈ spans, AgreeOn (fun x => s.pos ≤ x ∧ x < s.pos+s.len) (readAt src mode) (readAt out mode)

def check (src b : ByteArray) (ws : Words) (rs : List Span) (m : ProgramTableUse)
    (frame : ModeVirtual.HeaderSource b ws) : Except String (PLift (kept src (emit b ws) rs m)) := do
  let ⟨(_,prior,_),old⟩ ← marked (world src m 4096)
  let ⟨(_,target,_),placed⟩ ← marked (world b m 4096)
  if ok : ∀ s ∈ rs, ∀ j : Fin s.len,
      sameByte (point src prior (s.pos+j)) (prospect b ws target (s.pos+j)) = true then
    return ⟨by
      intro s hs x hx
      have j : x-s.pos<s.len := by omega
      have k := equal_ok (ok s hs ⟨x-s.pos,j⟩)
      simpa only [readAt,old,world_frame frame,placed,bind,Except.bind,point_frame,
        Nat.add_sub_of_le hx.1] using k⟩
  else throw "incompatible file and zero values in original LOAD interval"

end TailFrame
