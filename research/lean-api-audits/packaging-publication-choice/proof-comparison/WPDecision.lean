import PackageDecision
import Std.Do.WP.SimpLemmas
open Patchelf.Elf Patchelf.CLI Std.Do
namespace PackageDecision
theorem chain (a : FlagArgs) (opts : Options) (src candidate : ByteArray)
    (check : ByteArray → Except String Unit)
    (Q : PostCond (Except String (ByteArray × ByteArray)) (.except String .pure)) :
    wp⟦attempt a opts src candidate check⟧ Q =
      wp⟦cachePathBytes a src candidate (fun _ => .error "")⟧
        (fun proposal => wp⟦checkedPathBytes a opts src proposal none⟧
          (fun final => Q.1 ((check final).map fun _ => (proposal, final)), Q.2), Q.2) := by
  simp only [attempt, WP.bind, WP.pure]
end PackageDecision
#print axioms PackageDecision.chain
