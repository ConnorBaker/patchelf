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
  let alias ← Dynamic.soname subject true
  let w := {world with sonames := fun key => if key == id then alias.toList else world.sonames key}
  let (_,opened) := register (search w []) path id w.resident
  let p ← ElfInput.readSlots subject sites
  let bound ← (interpret {w with resident := opened} p).mapError (toString ∘ repr)
  let reached := run (search w p.runpath) ⟨p.needed,none⟩ opened
  let rows ← Dynamic.read second
  let ds := rows.filterMap fun (tag,s) => if tag == 29 then some s else none
  unless ds.length ≤ 1 && !rows.any (·.1 == 15) do throw "expected a direct RUNPATH"
  let names := rows.filterMap fun (tag,s) => if tag == 1 then some s else none
  let later := run (search w (ds.flatMap (SearchPath.components · true))) ⟨names,none⟩ reached.residents
  unless later.stop matches .done do throw "second requester could not load its dependencies"
  return (alias,bound,later.selected)
end PackageBinding
