import Patchelf.Elf.ClassPathSlot
namespace Patchelf.Elf.ClassView
def priorSetClassPath (input : ByteArray) (text : ByteArray) (force : Bool)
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
        let versions ← mipsPathVersions source
        let cleaned ← mipsPathSource (← view source) source false
        let out ← insertDynamicString cleaned text tag false none page false true (mipsPath := true)
        let visible := (StringTable.findNullFrom text 0 0).getD text
        retainMipsRoles source out (some fun rs => rs.map fun (k,v) => if pathTag k then (tag,visible) else (k,v))
        need ((← mipsPathObjects source) == (← mipsPathObjects out)) "MIPS initial object value changed"
        need (versions == (← mipsPathVersions out)) "MIPS version or symbol meaning changed"
        retainRuntimeRelocations source out
        return out
      unless appendedPath refs tag text do throw why
    let out ← insertDynamicString source text tag false none page keepOld true
    retainedPathStorage (← view source) (← view out) source out
    return out
  else insertPath input text force interp page keepOld

end Patchelf.Elf.ClassView
