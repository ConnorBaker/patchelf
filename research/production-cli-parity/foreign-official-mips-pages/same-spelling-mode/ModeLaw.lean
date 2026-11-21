import Patchelf.Elf.ClassPathSlot
namespace Patchelf.Elf.ClassView
def originalSet (input : ByteArray) (text : ByteArray) (force : Bool)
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
      let previous := do
        unless appendedPath refs tag text do throw why
        let out ← insertDynamicString source text tag false none page keepOld true
        retainedPathStorage (← view source) (← view out) source out
        return out
      match previous with
      | .ok out => return out
      | .error previousError =>
        unless linuxMips32 source && interp.isNone && !keepOld && !text.isEmpty do throw previousError
        let versions ← mipsPathVersions source
        let cleaned ← mipsPathSource (← view source) source false
        let out ← insertDynamicString cleaned text tag false none page false true (mipsPath := true)
        let visible := (StringTable.findNullFrom text 0 0).getD text
        retainMipsRoles source out (some fun rs => rs.map fun (k,v) => if pathTag k then (tag,visible) else (k,v))
        need ((← mipsPathObjects source) == (← mipsPathObjects out)) "MIPS initial object value changed"
        need (versions == (← mipsPathVersions out)) "MIPS version or symbol meaning changed"
        retainRuntimeRelocations source out
        return out
  else insertPath input text force interp page keepOld


private theorem ok_bind (x : α) (f : α → Except ε β) : (Except.ok x >>= f) = f x := rfl

attribute [local irreducible] replaceSlot insertPath insertDynamicString mipsPathSource
  mipsPathVersions mipsPathObjects linuxMips32 StoredRunpath.setWithCapacity StoredRunpath.samePath
  retainRuntimeRelocations retainedPathStorage retainMipsRoles View.setInterpreter in
theorem changed_spelling (source : view src = .ok v) (rows : v.dynamicStrings src = .ok rs)
    (fresh : rs.any (fun (k,n) => pathTag k && n == text) = false) :
    setClassPath src text force ip page keep = originalSet src text force ip page keep := by
  simp only [setClassPath, originalSet, source, ok_bind, rows, fresh, Bool.and_false, Bool.false_eq_true,
    ↓reduceIte, pure_bind]
  congr 1

/-- Source licensing fixes every enrolled original byte window and each selected tag and spelling. -/
theorem assignedMode (plan : mipsModePlan v src text tag = .ok (words,reads))
    (licensed : StoredNeeded.Licensed src words reads) :
    (mipsModePlan v src text tag >>= fun (ws,rs) => DynamicRows.write src ws rs) =
      .ok (StoredNeeded.emit src words) ∧
    (∀ cell, (cell,StoredNeeded.encode v.format cell.len tag) ∈ words → tag < 256^cell.len →
      StoredNeeded.index v.format (cell.bytes (StoredNeeded.emit src words)) = tag) ∧
    (∀ pool ∈ reads, ∀ i, (StringTable.mk (pool.bytes src)).lookup i = some text →
      (StringTable.mk (pool.bytes (StoredNeeded.emit src words))).lookup i = some text) ∧
    ∀ r ∈ reads, r.bytes (StoredNeeded.emit src words) = r.bytes src := by
  refine ⟨?_,?_,?_,fun _ h => DynamicRows.preserved licensed h⟩
  · rw [plan]; exact DynamicRows.write_useful licensed
  · intro cell member fit
    rw [DynamicRows.written licensed member]
    exact StoredNeeded.index_encode fit
  · intro pool member i original
    rwa [DynamicRows.preserved licensed member]
end Patchelf.Elf.ClassView
