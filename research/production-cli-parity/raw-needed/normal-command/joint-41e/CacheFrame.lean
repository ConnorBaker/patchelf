import Patchelf.CLI.Flags
namespace Patchelf.Research.RawNeededCommand
open Elf Elf.ClassView Elf.StoredNeeded CLI

/-- Captured original cache reads, with permissions for the actual planned writes. -/
structure CacheFrame (src : ByteArray) (ws : Words) where
  spans : List Span
  source : (noRuntimeCache src.size).run src = .ok ((),spans)
  licensed : Licensed src ws spans

theorem CacheFrame.target (c : CacheFrame src ws) :
    (noRuntimeCache (emit src ws).size).run (emit src ws) = .ok ((),c.spans) := by
  rw [emit_size]
  exact (noRuntimeCache src.size).replay c.source (fun s h => emit_read c.licensed h)

def qualifyCache (src : ByteArray) (ws : Words) : Except String (CacheFrame src ws) := do
  match h : (noRuntimeCache src.size).run src with
  | .error e => .error e
  | .ok ((),spans) =>
    if license : Licensed src ws spans then
      .ok ⟨spans,h,license⟩
    else .error "planned dependency writes change a registered cache read"

/-- Non-MIPS is an explicit source profile; this guard does not inspect a future file. -/
def NonMips (src : ByteArray) : Prop :=
  ((Format.mk false (src[5]? == some 2)).field src
    (Format.mk false (src[5]? == some 2)).header 0 .machine == 8) = false

theorem nonMips_skip (h : NonMips src) (dst : ByteArray)
    (action : Option (Array (Nat × ByteArray) → Array (Nat × ByteArray))) :
    retainMipsRoles src dst action = .ok () := by
  have off : linuxMips32 src = false := by
    simp only [NonMips] at h
    simp [linuxMips32,h]
  simp [retainMipsRoles,off,pure,Except.pure]
end Patchelf.Research.RawNeededCommand
