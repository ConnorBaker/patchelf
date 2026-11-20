import StoredSonameEffect
import SonameRelocations
import LinkedVerdef
import RuntimeVerdef

open Patchelf.Elf ClassView StoredNeeded
namespace Patchelf.Research.StoredSoname

structure Prepared (src text : ByteArray) where
  v : View
  read : view src = .ok v
  dso : v.objType = 3
  visible : (StringTable.mk (text.push 0)).lookup 0 = some text
  plan : Plan v src text
  refs : Soname.RoleProjection v src plan.words (sonameRequest · text)
  edit : refs.before.all (fun r => sonameMeaning r == some text) = false
  numeric : Numeric plan
  relocs : retainRuntimeRelocations src (emit src plan.words) = .ok ()

/-- Every test reads the original bytes, the request or the two proposed row assignments. -/
def prepare (src text : ByteArray) : Except String (Prepared src text) := do
  let ⟨v,h⟩ ← marked (view src)
  let ⟨d⟩ ← Soname.demand (v.objType = 3) "expected ET_DYN"
  let ⟨t⟩ ← Soname.demand ((StringTable.mk (text.push 0)).lookup 0 = some text) "embedded NUL"
  let p ← qualify v src text
  let r ← Soname.qualifyProjection v src p.words (sonameRequest · text) id h
  let ⟨e⟩ ← Soname.demand (r.before.all (fun row => sonameMeaning row == some text) = false) "identity edit"
  let ⟨n⟩ ← qualifyNumeric p
  let ⟨k⟩ ← Soname.qualifyRelocations v src p.words h r
  return ⟨v,h,d,t,p,r,e,n,k⟩

structure Versioned (extent : Nat) (src text : ByteArray) extends Prepared src text where
  linked : SonameVerdef.Linked.Result src plan.words
  runtime : SonameVerdef.Runtime.Result extent src plan.words

def prepareVersioned (extent : Nat) (src text : ByteArray) : Except String (Versioned extent src text) := do
  let a ← prepare src text
  let l ← SonameVerdef.Linked.qualify src a.v a.plan.words a.read a.refs
  let r ← SonameVerdef.Runtime.qualify extent src a.v a.plan.words a.read a.refs
  return ⟨a,l,r⟩

/-- Both definitions observers reopen their own roots. Their observations can differ. -/
theorem useful {extent src text} (admit : (prepareVersioned extent src text).isOk = true)
    (page : Nat) (keep : Bool) : ∃ (out : ByteArray) (a : Versioned extent src text),
    prepareVersioned extent src text = .ok a ∧ setClassSoname src text page keep = .ok out ∧
    a.v.stringRoles src = .ok a.refs.before ∧
    (do let v ← view out; v.stringRoles out) = .ok (a.refs.before.map (sonameRequest · text)) ∧
    a.v.format.rows out a.plan.linked.table = .ok a.plan.linking.result ∧
    a.v.format.rows out a.plan.runtime.table = .ok a.plan.running.result ∧
    SonameVerdef.Linked.observe src = .ok a.linked.seen ∧ SonameVerdef.Linked.observe out = .ok a.linked.seen ∧
    SonameVerdef.Runtime.observe extent src = .ok a.runtime.seen ∧
    SonameVerdef.Runtime.observe extent out = .ok a.runtime.seen := by
  cases h : prepareVersioned extent src text with
  | error e => simp [h,Except.isOk,Except.toBool] at admit
  | ok a =>
    have run := (set_stored page keep a.read a.dso a.visible a.plan a.refs.toActionReadback a.edit a.relocs).1
    exact ⟨_,a,rfl,run,a.refs.source,by simp [a.refs.targetView,a.refs.target,bind,Except.bind],
      a.numeric.1,a.numeric.2,a.linked.source,a.linked.target,a.runtime.source,a.runtime.target⟩

#print axioms useful
end Patchelf.Research.StoredSoname
