import ProjectedStored
import ProjectedClass
import ProjectedSame
import SourceAcquisition
import PathAfterDrop
open Patchelf Patchelf.Elf Patchelf.CLI ClassView StoredNeeded
open ResolutionCache.Phases ResolutionCache.Projection OriginalComparison OrdinaryFitting
namespace CacheFitImage

def defaultPhase (src text : ByteArray) (a : Ready src e) (next : ParsedElf)
    (s : Source opts (emit src a.x.val) text next.elf) (mode : opts.forceRpath=false) :
    Except String (PLift (∀ (dbg : Bool) (frame : NoteFrame),
      flagPathResult {opts with debug := dbg} (cachedState (emit src a.x.val) next frame) text =
      .ok (.bytes (emit (emit src a.x.val) s.words)))) := do
  let c ← conversionFrom src text a.x.val a.v a.valid ((view_eq a.enough a.valid).trans a.model)
  let u ← projectedBlock src a.x.val a.valid c
  let ⟨denied⟩ ← storedFrom src text a.x.val a.valid
  let p ← sameFrom src a.x.val a.valid s
  let ⟨tail⟩ ← Research.Soname.demand (appendedPath c.refs 29 text=false) "appended path alternative"
  have declines (page : Nat) (keep : Bool) : (setClassPath (emit src a.x.val) text false none page keep).toOption=none := by
    have denied' := denied.first c.v
    cases full : StoredRunpath.setWithCapacity c.v (emit src a.x.val) text with
    | ok out => simp [full,Except.toOption] at denied'
    | error why => simp [setClassPath,c.header,full,denied.same,c.refsRead,c.present,u.slot page,tail,
        bind,Except.bind,pure,Except.pure,Except.toOption]
  return ⟨by
    intro dbg frame
    let opt : Options := {opts with debug := dbg}
    let plan : Source opt (emit src a.x.val) text next.elf := {s with schedule := s.schedule}
    have same : SameSlot plan := ⟨p.first,p.single,p.mode,p.changed,p.dynamic,p.fits,p.tags,p.tail,p.schedule,p.original⟩
    have no : cacheFreePath? opt (emit src a.x.val) text false frame=none := by simp [opt,cacheFreePath?,mode,declines]
    have tag := p.mode
    rw [mode] at tag
    change flagPathResult opt _ _ = _
    simp only [flagPathResult,cachedState,Option.isSome_none,no]
    simpa [same.single,opt,plan,tag,mode] using same.rowResult⟩
end CacheFitImage
#print axioms CacheFitImage.defaultPhase
