import StoredSonameSource
import SonamePublication

namespace Patchelf.Research.StoredSoname
open Patchelf Elf ClassView StoredNeeded CLI Research

structure Command (extent : Nat) (src text : ByteArray) extends Versioned extent src text where
  foreign : (src[4]? == some 1 || src[5]? == some 2) = true
  other : SonamePublication.otherMachine src = true
  ss : List Span
  cache : (noRuntimeCache src.size).run src = .ok ((),ss)
  licensed : Licensed src plan.words ss

def prepareCommand (extent : Nat) (src text : ByteArray) : Except String (Command extent src text) := do
  let a ← prepareVersioned extent src text
  let ⟨f⟩ ← Soname.demand ((src[4]? == some 1 || src[5]? == some 2) = true) "expected class-dispatched file"
  let ⟨m⟩ ← Soname.demand (SonamePublication.otherMachine src = true) "source requires MIPS publication"
  let ⟨(_,ss),h⟩ ← marked ((noRuntimeCache src.size).run src)
  let ⟨l⟩ ← Soname.demand (Licensed src a.plan.words ss) "cache bytes changed"
  return ⟨a,f,m,ss,h,l⟩

theorem command_useful {src text extent} (admit : (prepareCommand extent src text).isOk = true)
    (word dest : String) (initial entered : Void IO.RealWorld)
    (resolved : resolvePathValue word 2 true initial = .ok text entered)
    (literal : dest.startsWith "@" = false) (named : dest ≠ "")
    (reached : NeededPublic.Reached src entered) :
    ∃ (a : Command extent src text), prepareCommand extent src text = .ok a ∧
      main (SonamePublication.argv word dest) initial = NeededPublic.command dest (emit src a.plan.words) entered ∧
      setClassSoname src text 4096 false = .ok (emit src a.plan.words) ∧
      Numeric a.plan ∧
      (do let b := emit src a.plan.words; let v ← view b; v.stringRoles b) = .ok (a.refs.before.map (sonameRequest · text)) ∧
      SonameVerdef.Linked.observe (emit src a.plan.words) = SonameVerdef.Linked.observe src ∧
      SonameVerdef.Runtime.observe extent (emit src a.plan.words) = SonameVerdef.Runtime.observe extent src := by
  cases h : prepareCommand extent src text with
  | error e => simp [h,Except.isOk,Except.toBool] at admit
  | ok a =>
    have run := (set_stored 4096 false a.read a.dso a.visible a.plan a.refs.toActionReadback a.edit a.relocs).1
    exact ⟨a,rfl,SonamePublication.main_at word dest text src a.plan.words initial entered resolved literal named
      reached a.foreign a.read a.dso a.refs.source run a.other a.cache a.licensed,run,a.numeric,
      by simp [a.refs.targetView,a.refs.target,bind,Except.bind],a.linked.target.trans a.linked.source.symm,
      a.runtime.target.trans a.runtime.source.symm⟩

#print axioms command_useful
end Patchelf.Research.StoredSoname
