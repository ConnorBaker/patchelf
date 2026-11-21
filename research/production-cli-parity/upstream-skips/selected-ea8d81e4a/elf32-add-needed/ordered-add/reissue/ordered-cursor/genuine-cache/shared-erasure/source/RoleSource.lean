import OriginalPrimary
import GuardProjection
import ImportCommand
import SelectedObjects
open Patchelf Elf CLI ClassView I386Image StoredNeeded OrderedAdd
namespace CacheRetry
set_option linter.unusedSimpArgs false
/-- A source projection of all three original-to-final string roles and the real
    relocation/import/object guard, for any original-derived scheduled words. -/
def originalRoles (src : ByteArray) (ws : Words) (pool : ClassView.Section)
    (fmt : Format) (rows : Array (Nat × Nat)) (edit : DependencyEdit) :
    Except String (PLift (keepDependencyRoles src (emit src ws) edit=.ok ())) := do
  let ⟨license⟩ ← I386Image.demand (Licensed src ws [pool.file]) "assignments change the linked pool"
  let p := CompiledDependencies.stable src ws pool fmt
  have eq : p.out=emit src ws := CompiledDependencies.stable_out license
  let ⟨frame⟩ ← p.enroll
  let g ← p.geometry frame
  let ⟨active⟩ ← p.active frame g rows
  let ⟨ns,reads⟩ ← DependencyGuard.names p frame g rows active
  let ⟨reloc⟩ ← p.relocations frame g rows active
  let ⟨os,objects,projected⟩ ← I386Object.selected src p frame g
  let a ← (← ImportPlacement.original src).capture
  let ⟨pkt,imports,fresh⟩ ← ImportPlacement.fromOriginal src .empty a p rows frame g active
  let ⟨v,parsed⟩ ← getRead (view src)
  let ⟨before,names⟩ ← getRead (v.stringRoles src pathStringTag)
  let ⟨action⟩ ← I386Image.demand ((ns == before.map edit.tagged)=true) "projected string action differs"
  let ⟨ip⟩ ← I386Image.demand ((pkt==pkt)=true) "import equality"
  let ⟨op⟩ ← I386Image.demand ((os==os)=true) "object equality"
  return ⟨by
    rw [←eq]
    have i : checkI386Imports pkt p.out=.ok () := by simp [checkI386Imports,fresh,ip,need,bind,Except.bind,pure,Except.pure]
    change retainRuntimeRelocations src p.out = .ok () at reloc
    simp [keepDependencyRoles,keepDependencyPayloads,show p.src=src from rfl,reloc,imports,i,
      objects,projected,op,parsed,names,g.parsed,reads.1,action,need,bind,Except.bind,pure,Except.pure]⟩
end CacheRetry
#print axioms CacheRetry.originalRoles
