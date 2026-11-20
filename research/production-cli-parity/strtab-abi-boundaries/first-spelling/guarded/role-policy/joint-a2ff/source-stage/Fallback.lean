import FirstFlags
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
namespace FirstStage

theorem noStored (b path : ByteArray) (v : View) (old : StoredRunpath.read b = .error why)
    (bad : StoredRunpath.capacityPlan b = .error noCapacity) :
    (StoredRunpath.setWithCapacity v b path) = .error noCapacity ∧ StoredRunpath.samePath b path = false := by
  simp [StoredRunpath.setWithCapacity,StoredRunpath.set,StoredRunpath.prepare,StoredRunpath.capacitySource,bad,old,
    StoredRunpath.samePath,StoredRunpath.observe,Bind.bind,Except.bind]
  rfl

set_option maxRecDepth 4096 in
theorem alternate (b path : ByteArray) (force : Bool) (v : View) (dyn pool : ClassView.Section)
    (viewOK : view b = .ok v) (stored : StoredRunpath.read b = .error why)
    (bad : StoredRunpath.capacityPlan b = .error noCapacity)
    (linked : v.dynamicStrings b = .ok #[]) (dn : v.section b ".dynamic" = .ok dyn)
    (pn : v.section b ".dynstr" = .ok pool) (poolOwner : uniqueIndex v.sections (· == pool) "dynamic string pool" = .ok ix)
    (cache : (v.section b ".note.nixos.ldcache").isOk = false) (nonempty : path.isEmpty = false)
    (missing : runtimeStrings v b = .error msg) :
    setClassPath b path force none 4096 false = .error msg := by
  obtain ⟨st,same⟩ := noStored b path v stored bad
  cases force <;> simp [setClassPath,viewOK,st,same,linked,insertPath,insertDynamicString,dn,pn,poolOwner,cache,
    nonempty,missing,need,Bind.bind,Except.bind,pure,Except.pure]

end FirstStage
#print axioms FirstStage.alternate
