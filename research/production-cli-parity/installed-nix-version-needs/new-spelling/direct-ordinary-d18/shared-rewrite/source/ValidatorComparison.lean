import D18FittingRun
import ValidSlot
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.CLI
namespace PriorFittingChecks
open Patchelf.Research.FittingSlot
deriving instance DecidableEq for StringTable
def fact (p : Prop) [Decidable p] : Option (PLift p) := if h : p then some ⟨h⟩ else none

def pick (o : Option α) : Option { a // o = some a } :=
  match o with | some a => some ⟨a,rfl⟩ | none => none

def originalValidation (e : ElfFile) : Option (PLift (OriginalValidation e)) := do
  let ⟨v⟩ ← fact e.IsValid
  let ⟨l⟩ ← fact (layoutAlreadyValid e = true)
  let ⟨i⟩ ← fact e.ptInterpAgreement
  let ⟨d⟩ ← fact e.ptDynamicAgreement
  let ⟨c⟩ ← fact e.segmentCongruence
  let ⟨s⟩ ← fact e.sectionFileInSomePtLoad
  return ⟨⟨v,l,i,d,c,s⟩⟩
theorem pick_eq {α : Type u} : @pick α = @Patchelf.Research.FittingSlot.pick α := by
  funext o
  cases o <;> rfl

end PriorFittingChecks
namespace DirectParser
open DirectFitting Patchelf.Research.FittingSlot
def previousCheckOriginal (q : SlotPlan opts src text e) (header : Parse.parseHeader src = .ok e.header)
    (parsed : parseImage src = .ok e) : Option (PLift (∃ pe,
      parse (emit src [(q.slot.span,q.slot.bytes)]) = .ok pe ∧ validateElfFile pe.elf = .ok ())) := do
  let ⟨i,selected⟩ ← PriorFittingChecks.pick e.dynstrIdx
  let ix := q.row.value.toNat
  let n := q.slot.stop
  let ⟨c⟩ ← coordinates? q i ix n header parsed
  let ⟨k⟩ ← PriorFittingChecks.fact (i < e.sections.size)
  let s := e.sections[i]'k
  let ⟨ty⟩ ← PriorFittingChecks.fact (s.type = Layout.ShType.SHT_STRTAB)
  let ⟨len⟩ ← PriorFittingChecks.fact (s.encodedSize = q.tv.dynstr.size)
  let ⟨shstr⟩ ← PriorFittingChecks.fact (i ≠ e.header.shstrndx.toNat)
  let ⟨interp⟩ ← PriorFittingChecks.fact (e.interpIdx ≠ some i)
  let ⟨old⟩ ← PriorFittingChecks.fact (e.dynstr = some q.tv.dynstr.toTable)
  let ⟨v⟩ ← PriorFittingChecks.originalValidation e
  let ⟨initial⟩ ← PriorFittingChecks.fact (q.tv.dynstr.bytes[0]? = some 0)
  let ⟨pos⟩ ← PriorFittingChecks.fact (0<ix)
  let owner : PoolOwner e i := ⟨fun _ => ty,selected,shstr,by intro j hj eq; subst eq; exact interp hj⟩
  let support : SourceSize e i q.tv.dynstr.size := ⟨owner,k,len⟩
  return ⟨(c.validated q support old v initial pos).imp fun _ h => ⟨h.1,h.2.2⟩⟩
theorem check_eq : @previousCheckOriginal = @checkOriginal := by
  unfold previousCheckOriginal checkOriginal
  simp only [PriorFittingChecks.pick_eq]
  rfl

end DirectParser
namespace Patchelf.Research.FittingCommand
open FreshPath MappedPathSet VersionSupport DirectFitting
private def previousDebug (q : SlotPlan (options dest false) src text e) (dbg : Bool) :
    SlotPlan (options dest dbg) src text e :=
  { q with modes := q.modes }

/-- One source-selected physical assignment supplies every observation and the public command. -/
def previousDirect (src text : ByteArray) (file dest : String) (queries : List (ByteArray × ByteArray) := []) :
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
  let some ⟨validated⟩ := DirectParser.previousCheckOriginal q header image | throw "original parser footprint or validation"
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
    have step := FittingSlot.resumeDirect cfg pe next (previousDebug q dbg) parsed reopened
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

open Elf Elf.ClassView Elf.StoredNeeded CLI DirectFitting
def previousRun (src : ByteArray) (text file dest : String) (queries : List (ByteArray × ByteArray) := []) :
    Except String ((pe : ParsedElf) × (q : SlotPlan (options dest false) src text.toUTF8 pe.elf) × PLift
      (let out := emit src [(q.slot.span,q.slot.bytes)]
       parse src = .ok pe ∧ NixReference.Changes src out queries ∧
       (∀ r ∈ q.slot.reads, r.bytes out = r.bytes src) ∧
       (∀ dbg, Public src text.toUTF8 out file dest dbg) ∧ DirectRuns src out text.toUTF8 text dest file)) := do
  let ⟨literal⟩ ← Soname.demand (text.contains '�' = false ∧ text.startsWith "@" = false ∧
    dest.startsWith "@" = false ∧ dest ≠ "") "expected a literal path and nonempty output filename"
  let ⟨positional⟩ ← Soname.demand (file ≠ "--help" ∧ file ≠ "-h" ∧ file ≠ "--version" ∧
    file ≠ "--replace-needed" ∧ file ∉ switches ∧ file ∉ operands) "expected a positional filename"
  let ⟨pe,q,⟨p,query,reads,admit⟩⟩ ← previousDirect src text.toUTF8 file dest queries
  let ⟨raw,path,name,named⟩ := literal
  let ⟨help,short,version,replace,sw,op⟩ := positional
  return ⟨pe,q,⟨p,query,reads,admit,literal_run text dest file src _ raw path name named help short version replace sw op admit⟩⟩

theorem direct_eq : @previousDirect = @direct := by
  unfold previousDirect direct
  rw [DirectParser.check_eq]
  rfl

theorem same_run (src : ByteArray) (text file dest : String) (queries : List (ByteArray × ByteArray)) :
    directRun src text file dest queries = previousRun src text file dest queries := by
  unfold directRun previousRun
  rw [direct_eq]
  rfl
end Patchelf.Research.FittingCommand
#print axioms Patchelf.Research.FittingCommand.same_run
