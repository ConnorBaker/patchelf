import CheckedCaller
import MipsVersionPublication
open Patchelf Elf ClassView Fields Fields.VersionGrowth
namespace Patchelf.Research.Growth
structure Qualified (src raw : ByteArray) (page : Nat) extends Ready src raw page where
  mappedRoles : ∀ out, choice.plan.emit=.ok out → retainMipsRoles src out (some (action raw))=.ok ()
  objects : ∀ out, choice.plan.emit=.ok out → objectCheck src out=.ok () ∧ mipsPathObjects out=mipsPathObjects src
  versions : ∀ out, choice.plan.emit=.ok out →
    mipsGrowthWith src raw 15 (fun _ => .ok out)=versionCheck src raw out ∧ mipsPathVersions out=mipsPathVersions src
  relocs : ∀ out, choice.plan.emit=.ok out → retainRuntimeRelocations src out=.ok ()

abbrev Realizes (x : Ready src raw page) (out : ByteArray) :=
  setClassPath src raw true none page false=.ok out ∧
    (x.o.move x.b raw).file.bytes out=x.o.pool.file.bytes x.b++raw.push 0 ∧
    (do (← view out).dynamicStrings out)=.ok (changed x.early.refs (visibleText raw)) ∧
    (do runtimeStrings (← view out) out)=.ok (changed x.early.refs (visibleText raw)) ∧
    retainMipsRoles src out (some (action raw))=.ok () ∧
    mipsPathObjects out=mipsPathObjects src ∧ mipsPathVersions out=mipsPathVersions src ∧
    retainRuntimeRelocations src out=.ok ()

/-- An admitted source computes a file just by executing the elected writes.
The dependent result identifies it with the normal checked setter and the
original source's two requested string meanings. -/
def realize (x : Qualified src raw page) : {out // Realizes x.toReady out} := by
  have ok := finishPublic x.toReady x.mappedRoles
    (fun b em => (x.objects b em).1)
    (fun b em => (x.versions b em).1) x.relocs
  match em : x.choice.plan.emit with
  | .error e => exact False.elim (by obtain ⟨_,_,h,_⟩ := ok; rw [em] at h; cases h)
  | .ok out =>
    refine ⟨out,?_⟩
    obtain ⟨b,pub,e,pool,linked,mapped⟩ := ok
    cases e.symm.trans em
    exact ⟨pub,pool,linked,mapped,x.mappedRoles _ em,(x.objects _ em).2,
      (x.versions _ em).2,x.relocs _ em⟩
end Patchelf.Research.Growth
#print axioms Patchelf.Research.Growth.realize
