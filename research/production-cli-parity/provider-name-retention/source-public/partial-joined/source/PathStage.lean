import PlainExact
import ProviderEffect
import ElectionNames
open Patchelf.Elf ClassView StoredNeeded MappedRequirements NeededReplacement ClassView.NeededRoleRows VersionWord.Joint
namespace ProviderSource
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
deriving instance DecidableEq for Format, ClassView.Section, Segment, View
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000 in
def fittedOrdinary (src text : ByteArray) (o : Owner src) (needed : Option ByteArray) (a : FittedInput) :
    Except String {ws // ∀ page, fittedBody src text page needed a = .ok (emit src ws)} := do
  let q := a.window.pos
  let ws : Words := [(a.window,rewritePathRange (a.window.bytes src) 0 a.old.size text)]
  let ⟨valid⟩ ← needProof (Licensed src ws []) "path beyond source"
  let p ← MixedStorage.whole src ws o valid
  let ⟨f,id⟩ ← record (identify src)
  let ⟨shape⟩ ← needProof (f = o.source.view.format ∧ Licensed src ws (MappedElection.support src o.source.view)) "header shares path"
  have sel := MappedElection.selectors src ws o.source.view (shape.1 ▸ id) o.header shape.2
  let ⟨(fmt,tables),rs⟩ ← record (observeRelocationSites src fun _ _ _ sites => sites)
  let ⟨origins,os⟩ ← record (a.v.i386ProgramOrigins src ((a.v.i386Pages src).getD []))
  let ⟨ok⟩ ← needProof (a.v = o.source.view ∧ a.oldTag = a.tag ∧ a.sharedString = false ∧
    a.writable = true ∧ a.alternatives = true ∧ a.defs.isNone = true ∧ (needed.isSome || a.roles.all (· == a.refs)) = true ∧
    ((a.v.i386Pages src).getD []).isEmpty = false ∧ StringTable.findNullFrom text 0 0 = none ∧
    rewritePathRange src q (q+a.old.size) text = emit src ws ∧
    (tables.flatten.all fun site => site.read src == site.read (emit src ws)) = true ∧
    p.target.names = a.roles.map (fun rs => match needed with
      | some old => replacedStrings rs 1 (some old) text
      | none => rs.map fun (k,val) => if pathTag k then (a.tag,text) else (k,val))) "outside original fitted-write profile"
  let ⟨v,old,shared,wr,alt,defs,uniform,pg,plain,assign,kept,required⟩ := ok
  have nr : o.source.view.stringRoles (emit src ws) = .ok p.target.names := by
    have h := Mixed.names_of_elect p.elected
    rw [show (do (← view (emit src ws)).stringRoles (emit src ws)) = (view (emit src ws) >>= fun z => z.stringRoles (emit src ws)) from rfl,sel.1] at h
    exact h
  have orig : a.v.stringRoles (emit src ws) = .ok p.target.names := by rw [v]; exact nr
  have n : a.defs = none := Option.isNone_iff_eq_none.mp defs
  return ⟨ws,fun page => by
    rw [v] at pg os
    unfold fittedBody
    cases needed <;> simp only [Option.isSome_none,Option.isSome_some,Bool.true_or,Bool.false_or] at uniform required ⊢ <;> simp only [shared,wr,alt,old,rs,pg,os,plain,assign,q,kept,required,orig,uniform,n,v,sel.1,nr,
      requestedCString,fittedFinish,Bool.false_and,Bool.true_and,Bool.and_true,Bool.false_or,
      Bool.false_eq_true,beq_self_eq_true,if_true,if_false,bind,Except.bind,pure,Except.pure,Except.toOption,need]⟩

def pathStage (src text : ByteArray) (o : Owner src) :
    Except String {ws // ∀ page keep, setClassPath src text false none page keep = .ok (emit src ws)} := do
  let ⟨state,hfit⟩ ← record (fittedSource src text false 4096 none)
  let some a := state | throw "identity fitted path"
  let ⟨ws,body⟩ ← fittedOrdinary src text o none a
  let ⟨refs,rd⟩ ← record (o.source.view.dynamicStrings src)
  let ⟨foreign,path⟩ ← needProof (linuxMips32 src = false ∧ refs.any (fun (t,_) => t == 15 || t == 29) = true)
    "outside class-indexed SET"
  match fast : StoredRunpath.read src with
  | .ok _ => throw "earlier direct reader"
  | .error why =>
    have fit (page) (m : Bool) : replaceSlot src text false page none m = .ok (emit src ws) := by
      have hs : fittedSource src text false page none = .ok (some a) := hfit
      rw [MixedStage.replaceSlot_stage,hs]
      exact body page
    have prep : StoredRunpath.prepare o.source.view src text = .error why := by unfold StoredRunpath.prepare; rw [fast]; rfl
    have basic : StoredRunpath.set o.source.view src text = .error why := by unfold StoredRunpath.set; rw [prep]; rfl
    have cap : ∃ reason, StoredRunpath.capacitySource src = .error reason := by
      unfold StoredRunpath.capacitySource
      cases h : StoredRunpath.capacityPlan src with
      | error e => exact ⟨_,rfl⟩
      | ok c => have bad := c.source; rw [fast] at bad; cases bad
    have first : ∃ e, StoredRunpath.setWithCapacity o.source.view src text = .error e := by
      obtain ⟨e,cap⟩ := cap
      refine ⟨e,?_⟩
      simp [StoredRunpath.setWithCapacity,basic,cap,bind,Except.bind]
    have same : StoredRunpath.samePath src text = false := by simp [StoredRunpath.samePath,StoredRunpath.observe,fast,bind,Except.bind,Except.toOption]
    return ⟨ws,fun page keep => by obtain ⟨_,first⟩ := first; simp [setClassPath,o.header,rd,foreign,path,fit,first,same,bind,Except.bind,pure,Except.pure]⟩
end ProviderSource
