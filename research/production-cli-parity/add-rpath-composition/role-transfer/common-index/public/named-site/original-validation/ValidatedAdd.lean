import StoredSource
import StoredWire
open Patchelf.Elf
namespace RoleAppend
/-- Qualify the ADD assignment on the original, including the default named parser's
    declared section and loader predicates. The result retains its three-reader receipt. -/
def validatedOriginal (src arg : ByteArray) : Except String
    ((out : ByteArray) × {_receipt : Receipt src arg out // validateBytes out = .ok ()}) := do
  let ⟨out,r⟩ ← fromOriginal src arg
  let ⟨valid⟩ ← PackageRpath.Wire.sourceWire src r.words
  return ⟨out,r,r.emitted ▸ valid⟩
end RoleAppend
#print axioms RoleAppend.validatedOriginal
