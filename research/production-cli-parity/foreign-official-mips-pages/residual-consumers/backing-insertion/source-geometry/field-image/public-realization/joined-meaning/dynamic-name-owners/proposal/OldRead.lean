import Patchelf.Elf.ClassPathSlot
open Patchelf Elf ClassView
def original (src : ByteArray) := (do
  let v ← view src
  let linked ← PathVersionNeeds.sections src v
  let values ← v.worldValues src .both fun _ layers origins => do
    let roles ← origins.mapM (MappedRequirements.readRole v src layers)
    return (roles.map (fun r => r.strings.filter fun (tag,_) => !pathTag tag),
      MappedRequirements.rolesMeaning v.format roles [])
  let residual ← mipsPathResidual v src (← v.section src ".dynamic") (← v.section src ".dynstr")
  return (linked,values,residual) : Except String _)


example (src : ByteArray) : original src = mipsPathVersions src := by rfl
