import SelectedFrom
import Patchelf.CLI.Flags

open Patchelf.Elf ClassView Patchelf.CLI
namespace DirectFitting

/-- A single source selection carries the patch meaning for either requested
mode. The physical converter and body-prefix publication check are explicit. -/
theorem selectedMode (input body text : ByteArray) (bodySize : Nat) (e : ElfFile)
    (v : ValidElfFile) (row : DynEntry) (slot : MappedPathSet.VersionSlot input) (force : Bool)
    (valid : Adapter.ofElfFile e = .ok v)
    (one : (e.dynamic.getD #[]).filter (·.isRpathish) = #[row])
    (selected : exclusiveSlotAt? input e v row none (some text) = some (bounds,some slot))
    (fit : text.size ≤ slot.stop) :
    (∃ area index old, MappedPathSet.SlotFrom area index old text slot) ∧
    framedPathFile? input body bodySize e text force =
      (do let out ← (slot.convert (if force then 15 else 29)).toOption
          guard (out.extract 0 bodySize == body)
          return out) := by
  refine ⟨fromSelection selected,?_⟩
  unfold framedPathFile?
  rw [valid,one]
  change (do let (_,some chosen) ← exclusiveSlotAt? input e v row none (some text) | none
             guard (text.size ≤ chosen.stop)
             let out ← (chosen.convert (if force then 15 else 29)).toOption
             guard (out.extract 0 bodySize == body)
             return out) = _
  rw [selected]
  simp [fit,guard]


#print axioms selectedMode
end DirectFitting
