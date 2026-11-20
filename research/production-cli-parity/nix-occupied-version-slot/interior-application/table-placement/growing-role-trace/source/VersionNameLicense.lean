import GrowthVersionWindow
import VersionGrowRange
open Patchelf.Elf
namespace FixedOrigin.Version
abbrev KeptNames (old new : StringTable) :=
  (i : Nat) → Except String (PLift (∀ s, old.lookup i = some s → new.lookup i = some s))
abbrev NameSource := (old new : StringTable) → Except String (KeptNames old new)

def fromRewrite (old new : StringTable) (fresh : ByteArray) (lo hi : Nat)
    (ordered : lo ≤ hi) (big : hi-lo < fresh.size)
    (origin : new.bytes = ((rewritePathRange old.bytes lo hi fresh ++ fresh).push 0)) :
    KeptNames old new := fun i => do
  match h : old.lookup i with
  | none => return ⟨by simp⟩
  | some text =>
    let ⟨clear⟩ ← ensure (i+text.size < lo ∨ hi ≤ i) "original GNU name aliases reclaimed spelling"
    return ⟨by
      intro s x; cases x
      change (StringTable.mk new.bytes).lookup i = some text
      rw [origin]
      exact grow_name old.bytes fresh text lo hi i ordered big h clear⟩

end FixedOrigin.Version
#print axioms FixedOrigin.Version.fromRewrite
