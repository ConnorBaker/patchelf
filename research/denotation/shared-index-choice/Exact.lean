import Patchelf.CLI.Flags
open Patchelf Elf ClassView

/-- The original PathIndex election, including current beyond the scanned domain. -/
theorem exactPath (sites : Array PathIndex) (text : ByteArray) (site : PathIndex) (goals : Array ByteArray) :
    PathIndex.choose sites text site goals =
      let accepts := fun i => PathIndex.fits sites text site.field i goals
      if accepts site.old then some site.old
      else (List.range (min site.pool.bytes.size (256^site.field.len))).find? accepts := by
  cases h : PathIndex.fits sites text site.field site.old goals <;> simp [PathIndex.choose,h]

theorem exactNeeded (first : List Nat) (others : List (List Nat)) (current : Nat) (hold : Bool) :
    CLI.NeededIndex.choose first others current hold =
      (current :: first).find? (CLI.NeededIndex.allowed first others current hold) := rfl
