import ImportCommand
import SelectedObjects
open Patchelf Elf CLI ClassView PathVersionNeeds PoolAppend I386Image
namespace OrderedAddRetention
local instance : LawfulBEq ByteArray := ClassView.byteArrayLawfulBEq
deriving instance ReflBEq for VersionReference.Request
deriving instance ReflBEq for VersionReference.Binding
deriving instance ReflBEq for PathVersionNeeds.Import


local instance : ReflBEq I386Uses where
  rfl := by intro x; cases x with
    | inl a => exact (show (a == a) = true from BEq.rfl)
    | inr b => exact (show (b == b) = true from BEq.rfl)

structure Retained (src dst : ByteArray) where
  objects : List ObjectValue
  imports : ImportPlacement.Packet
  sourceObjects : i386PathObjects src=.ok objects
  outputObjects : i386PathObjects dst=.ok objects
  sourceImports : i386Imports src=.ok imports
  outputImports : i386Imports dst=.ok imports

def retained (src name : ByteArray) (p : Model) (frame : p.Frame) (g : Geometry p)
    (rows : Array (Nat × Nat))
    (active : p.v.activeRuntimeRows p.out g.ext.pos g.ext.len (some g.pages)=.ok rows) :
    Except String (Retained src p.out) := do
  let ⟨vs,ov,nv⟩ ← I386Object.selected src p frame g
  let ⟨is,oi,ni⟩ ← ImportPlacement.atPrepared src name p rows frame g active
  return ⟨vs,is,ov,nv,oi,ni⟩

theorem actual (e : Retained src out) :
    (do
      need ((← i386PathObjects src)==(← i386PathObjects out)) "inconsistent NEEDED realization"
      checkI386Imports (← i386Imports src) out) = .ok () := by
  simp [checkI386Imports,e.sourceObjects,e.outputObjects,e.sourceImports,e.outputImports,
    need,bind,Except.bind,pure,Except.pure]

theorem candidate (p : OrderedAdd.Plan src name anchor more)
    (acquired : OrderedAdd.prepareLayout src name page compact anchor more=.ok p) (e : Retained src p.image.out) :
    checkedAddLayout src name page compact anchor more=.ok p.image.out := by
  simp [checkedAddLayout,acquired,checkI386Imports,e.sourceObjects,e.outputObjects,e.sourceImports,
    e.outputImports,need,bind,Except.bind,pure,Except.pure]
end OrderedAddRetention
#print axioms OrderedAddRetention.retained
#print axioms OrderedAddRetention.candidate
