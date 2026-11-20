import FittingContract
import FittingOuter
import FittingActionSource
import FittingOccurrence
import FittingOS
import FittingDirectResume
import CheckedFromPlan
import DirectValidation
import SlotCap
import SourceQueries

open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.CLI
namespace Patchelf.Research.FittingCommand
open FreshPath MappedPathSet VersionSupport DirectFitting

private def withDebug (q : SlotPlan (options dest false) src text e) (dbg : Bool) :
    SlotPlan (options dest dbg) src text e :=
  { q with modes := q.modes }

/-- One source-selected physical assignment supplies every observation and the public command. -/
def direct (src text : ByteArray) (file dest : String) (queries : List (ByteArray × ByteArray) := []) :
    Except String ((pe : ParsedElf) × (q : SlotPlan (options dest false) src text pe.elf) ×
      PLift (let out := emit src [(q.slot.span,q.slot.bytes)]
        parse src = .ok pe ∧ NixReference.Changes src out queries ∧
        (∀ r ∈ q.slot.reads, r.bytes out = r.bytes src) ∧
        ∀ dbg, Public src text out file dest dbg)) := do
  let ⟨hd,h⟩ ← marked ((Parse.parseHeader src).mapError reprStr)
  have header : Parse.parseHeader src = .ok hd := by cases he : Parse.parseHeader src <;> simp_all [Except.mapError]
  let e := DirectParser.base src hd
  have image : parseImage src = .ok e := by unfold parseImage; rw [header]; rfl
  let ⟨good⟩ ← Soname.demand e.IsValid "invalid source ELF"
  let pe : ParsedElf := ⟨e,good⟩
  have parsed : parse src = .ok pe := by
    unfold parse; rw [image]; change (if h : e.IsValid then _ else _) = _; rw [dif_pos good]; rfl
  let some q := readSlotPlan (options dest false) src text pe.elf | throw "no source-selected fitting assignment"
  let ws := [(q.slot.span,q.slot.bytes)]
  let ⟨s,seen,ch,change,vers⟩ ← VersionSupport.Fitting.checkedFromPlan src text false q.area q.row.value.toNat q.slot.stop
  let ⟨origin⟩ ← Soname.demand (q.slot.span.pos = q.area.pos+q.row.value.toNat) "slot and pool coordinates differ"
  have eq := q.cap origin
  have check : check src s text false (emit src ws) = .ok (emit src ws) := eq.symm ▸ ch
  have changed : src ≠ emit src ws := eq.symm ▸ change
  have versions : VersionReads src (emit src ws) s := eq.symm ▸ vers
  let facts := VersionSupport.Fitting.publication_facts seen changed check
  have rel : retainRuntimeRelocations src (emit src ws) = .ok () := by
    obtain ⟨_,_,_,_,_,_,kept,_⟩ := facts; exact kept
  let ⟨queriesOk⟩ ← NixReference.changesResource src q.slot queries
  let ⟨os⟩ ← FittingOS.qualify src ws
  let ⟨arch⟩ ← Soname.demand (src[4]? = some 2 ∧ src[5]? = some 1 ∧ src[18]? = some 183) "ELF64 little AArch64"
  let ⟨ready⟩ ← occurrenceReady s text
  let some ⟨validated⟩ := DirectParser.checkOriginal q header image | throw "original parser footprint or validation"
  let ⟨_,names⟩ ← marked (commandSectionNames pe.elf)
  let parts := FileTrailer.split src pe.elf
  let ⟨frame⟩ ← Soname.demand ((pe.elf.header.objType != 2 && pe.elf.header.objType != 3) = false ∧
    parts.body = src ∧ (parts.holes.filter (FileTrailer.hasData src)).isEmpty = true ∧
    bounded s = false ∧ (pathProgramReads src pe.elf).isEmpty = true ∧ q.row.tag = .runpath) "ordinary source file frame"
  let action ← changedAction src text pe
  return ⟨pe,q,⟨parsed,queriesOk,q.result.2.2,by
    obtain ⟨kind,full,holes,large,noReads,mode⟩ := frame
    obtain ⟨next,reopened,typed⟩ := validated
    have valid : validateBytes (emit src ws) = .ok () := FittingOuter.valid_model _ next reopened typed
    obtain ⟨t,opened,has,meaning,_,version,_,objects⟩ := facts
    obtain ⟨oa,ob,ra,rb,ab,_⟩ := os
    obtain ⟨elected,goal,effect⟩ := ready.facts seen check
    have arch' : (src[4]? == some 1 || src[5]? == some 2) = false := by rw [arch.1,arch.2.1]; rfl
    obtain ⟨_,t',seen',_,policiesOk,_⟩ := check_observed check
    obtain rfl := Option.some.inj (Except.ok.inj (seen'.symm.trans opened))
    intro dbg
    let cfg := options dest dbg
    have step := FittingSlot.resumeDirect cfg pe next (withDebug q dbg) parsed reopened
      (Array.isEmpty_iff.mp noReads) rel mode
    have ordinary := FittingOuter.ordinary (args text dest #[file]) cfg src pe _ s parsed names kind rfl rfl
      full holes ((action.actions cfg dest #[file]).trans step) rfl seen large next reopened typed
    refine ⟨s,t',seen,opened,changed,meaning,eq_of_beq policiesOk,versions,valid,rel,objects,⟨oa,ob,ra,rb,ab⟩,
      check,ordinary,fun w₀ w₁ read => ?_⟩
    have low := publish text dest #[file] ⟨file⟩ cfg src _ s t' arch.1 arch.2.1 arch.2.2 changed
      ready.plain elected has opened (goal.trans (congrArg Except.ok meaning.symm)) version objects
      ⟨oa,ob,ra,rb,ab⟩ rel
    exact (preferred text dest #[file] cfg ⟨file⟩ src _ s arch' seen ordinary effect w₀ w₁ read).trans
      (congrFun low w₁)⟩⟩

end Patchelf.Research.FittingCommand
#print axioms Patchelf.Research.FittingCommand.direct
