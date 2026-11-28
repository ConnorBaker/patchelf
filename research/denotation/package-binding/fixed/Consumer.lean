import ElfInput
open Editor
open ElfDenotation.FiniteNeed
open private search from PackageBinding
namespace PackageBinding

/-- A DSO opened at a known pathname can satisfy its own imports and offer its
SONAME to the next requester. The second observation elects its ordered NEEDED
objects; its unversioned calls are observed separately in the process. -/
def laterLoads (world : World obj val) (subject second : ByteArray) (path : Name) (id : Nat) (sites : List Nat) :
    Except String (Option Name × List (Binding obj val) × List Nat) := do
  let (alias,p) ← ElfInput.offeringSlots subject sites
  let w := {world with sonames := fun key => if key == id then alias.toList else world.sonames key}
  let (_,opened) := register (search w p.path) path id w.resident
  let bound ← (interpret {w with resident := opened} p).mapError (toString ∘ repr)
  let reached := run (search w p.path) ⟨p.needed,none⟩ opened
  let (names,dirs) ← ElfInput.dependencies second
  let later := run (search w dirs) ⟨names,none⟩ reached.residents
  unless later.stop matches .done do throw "second requester could not load its dependencies"
  return (alias,bound,later.selected)
end PackageBinding
