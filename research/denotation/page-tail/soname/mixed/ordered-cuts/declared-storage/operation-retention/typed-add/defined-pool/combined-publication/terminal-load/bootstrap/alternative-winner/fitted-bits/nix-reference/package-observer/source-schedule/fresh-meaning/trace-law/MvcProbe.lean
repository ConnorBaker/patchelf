import RoleElection
import Std.Tactic.Do
open Patchelf.Elf ClassView Std.Do
example (src : ByteArray) :
    ⦃⌜True⌝⦄ pathNameSource src
    ⦃post⟨fun a => ⌜∀ s, a=some s → OrdinaryNames.Traced s⌝, fun _ => ⌜True⌝⟩⦄ := by
  unfold pathNameSource pathNameSourceFor
  mvcgen
