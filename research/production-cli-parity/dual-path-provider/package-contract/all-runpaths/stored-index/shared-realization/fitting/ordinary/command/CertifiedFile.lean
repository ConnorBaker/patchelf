import CommandSource
import OrdinaryRetained
import OrdinaryValidity

open Patchelf Patchelf.Elf Patchelf.CLI ClassView MappedPathSet StoredNeeded CanonicalFitting
namespace PackageRpath.Ordinary
open Fitting Publication

abbrev opts : Options := {forceRpath := true}

/-- Construct the ordinary file result and derive its reached IO action using the
    elected original file, requested bytes and original permissions of this placement. -/
def fromBytes (src text : ByteArray) (keep : List Span := []) : Except String (Result src text keep) := do
  let os ← Payload.original src
  let ⟨⟨pe,file⟩,parsed,stage,_⟩ ← bound opts src text (os.reads ++ keep)
  let ⟨sel,ordinary⟩ ← select opts src text pe.elf
  let ⟨roles,cap,retained,different,_,_⟩ ← OrdinaryRetained.selected sel src text
  let ⟨valid⟩ ← OrdinaryValidity.selected sel src text
  let rights ← Ingress.original src text pe.elf roles true 0 cap
  let facts ← fileFacts src pe roles
  have eqFile : sel.image opts src text = file.val :=
    RunResult.bytes.inj (Except.ok.inj (ordinary.symm.trans stage))
  have checked : check src roles text true file.val = .ok file.val := eqFile ▸ retained
  have wire : validateBytes file.val = .ok () := eqFile ▸ valid
  have changed : src ≠ file.val := eqFile ▸ different
  have chosen := firstChoice rights.down facts.down stage checked wire
  have observed := os.fitting file.property
  return ⟨file.val,⟨file.property.reads,file.property.size,fun s h =>
    file.property.retained s (List.mem_append_right _ h)⟩,wire,observed,
    commandOfMode parsed rights.down facts.down observed changed checked chosen⟩

end PackageRpath.Ordinary
#print axioms PackageRpath.Ordinary.fromBytes
