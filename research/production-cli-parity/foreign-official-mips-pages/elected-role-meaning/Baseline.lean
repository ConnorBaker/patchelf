import Patchelf.Elf.ClassPathSlot
open Patchelf Patchelf.Elf ClassView MappedRequirements
namespace RoleComparison
def oldMeaning (s : Source) (pairs : List StoredNeeded.Names) :=
  (s.objectData,s.names.map (Array.map fun (tag,name) => (tag,if tag == 1 then StoredNeeded.rename pairs name else name)),
   MappedRequirements.meaning (s.roles.map (·.requirements)) pairs,
   MappedDefinitions.meaning (s.roles.map (·.definitions)), s.roles.map (·.symbols.exports),
   s.roles.map fun r => r.symbols.table?.map (VersionReference.bindings s.view.format
     (r.requirements.map fun e => (e.provider,e.requirement.2)) pairs (!(r.dynamic.2.any (·.1 == 0x6ffffffc)))))


theorem source_eq (s : Source) (pairs) : s.meaning pairs = oldMeaning s pairs := rfl
def oldVersions (src : ByteArray) := (do
  let v ← view src
  let linked ← PathVersionNeeds.sections src v
  let worlds ← phtWorlds v (fun i => v.format.field src v.format.program (v.phBase i)) .both
  let values ← worlds.mapM fun (page,layers,origins) => do
    let roles ← origins.mapM fun origin => do
      let r ← MappedRequirements.readRole v src layers origin
      return {r with strings := r.strings.filter fun (tag,_) => !pathTag tag}
    let observed : MappedRequirements.Source := ⟨v,layers,#[],roles,[],[]⟩
    return (page,oldMeaning observed [])
  return (linked,values) : Except String _)


def oldSet (input : ByteArray) (text : ByteArray) (force : Bool)
    (interp : Option ByteArray) (page : Nat) (keepOld : Bool) : Except String ByteArray := do
  let v ← view input
  if !force && interp.isNone then
    if let .ok target := StoredRunpath.setWithCapacity v input text then return target
    if StoredRunpath.samePath input text then return input
  let refs ← v.dynamicStrings input
  if refs.any (fun (t,_) => t == 15 || t == 29) then
    let source ← match interp with
      | some ip => if ip.isEmpty then pure input else v.setInterpreter input ip
      | none => pure input
    let tag := if force then 15 else 29
    match replaceSlot source text force page (versionedMips := interp.isNone && !keepOld) with
    | .ok out => return out
    | .error why =>
      if linuxMips32 source && interp.isNone && !keepOld && !text.isEmpty && !appendedPath refs tag text then
        let versions ← oldVersions source
        let cleaned ← mipsPathSource (← view source) source false
        let out ← insertDynamicString cleaned text tag false none page false true (mipsPath := true)
        let visible := (StringTable.findNullFrom text 0 0).getD text
        retainMipsRoles source out (some fun rs => rs.map fun (k,v) => if pathTag k then (tag,visible) else (k,v))
        need ((← mipsPathObjects source) == (← mipsPathObjects out)) "MIPS initial object value changed"
        need (versions == (← oldVersions out)) "MIPS version or symbol meaning changed"
        retainRuntimeRelocations source out
        return out
      unless appendedPath refs tag text do throw why
    let out ← insertDynamicString source text tag false none page keepOld true
    retainedPathStorage (← view source) (← view out) source out
    return out
  else insertPath input text force interp page keepOld



example (src) : oldVersions src = mipsPathVersions src := rfl
theorem sameReader : oldVersions = mipsPathVersions := rfl

attribute [local irreducible] view StoredRunpath.setWithCapacity StoredRunpath.samePath View.dynamicStrings
  replaceSlot linuxMips32 appendedPath mipsPathSource insertDynamicString retainMipsRoles mipsPathObjects
  retainRuntimeRelocations retainedPathStorage insertPath View.setInterpreter mipsPathVersions

set_option maxHeartbeats 800000 in
example (src text force ip page keep) : oldSet src text force ip page keep =
  setClassPath src text force ip page keep := by
  unfold oldSet setClassPath
  simp only [sameReader]
  rfl
