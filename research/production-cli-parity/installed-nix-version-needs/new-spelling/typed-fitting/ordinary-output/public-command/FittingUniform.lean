import FittingPublic
import ParseSlot
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.CLI
namespace Patchelf.Research.FittingCommand
open FittingSlot FreshPath MappedPathSet VersionSupport
private theorem unique_bytes {a b : ByteArray}
    (h : (Except.ok (RunResult.bytes a) : Except CliError _) = .ok (.bytes b)) : a = b :=
  RunResult.bytes.inj (Except.ok.inj h)

def qualifiedAll (src text : ByteArray) (file dest : String) :
    Except String ((pe : ParsedElf) × (a : Accepted src text pe.elf false) ×
      PLift (parse src = .ok pe ∧ ∀ dbg, Public src text (emit src a.words) file dest dbg)) := do
  let opts := options dest false
  let ⟨pe,p⟩ ← marked ((parse src).mapError reprStr)
  have parsed : parse src = .ok pe := by cases h : parse src <;> simp_all [Except.mapError]
  let some a := original src text pe.elf false | throw "outside original fitting family"
  let some ⟨wire⟩ := physical a | throw "unsupported slot geometry"
  let ⟨(s,out),seen,body,check,changed,versions⟩ ← VersionSupport.Fitting.checked src text pe.elf opts
  have eq : out = emit src a.words := unique_bytes (body.symm.trans (wire.ordinary a (opts := opts)))
  let facts := VersionSupport.Fitting.publication_facts seen changed check
  have rel : retainRuntimeRelocations src (emit src a.words) = .ok () := by
    obtain ⟨_,_,_,_,_,_,kept,_⟩ := facts; exact eq ▸ kept
  let ⟨os⟩ ← FittingOS.qualify src a.words
  let ⟨arch⟩ ← Soname.demand (src[4]? = some 2 ∧ src[5]? = some 1 ∧ src[18]? = some 183) "ELF64 little AArch64"
  let ⟨ready⟩ ← occurrenceReady s text
  let some ⟨originalValid⟩ := originalValidation pe.elf | throw "original ELF validation"
  let ⟨edge⟩ ← Soname.demand (a.typed.dynstr.bytes[0]? = some 0 ∧ 0 < a.start) "reserved string index zero"
  let ⟨sep⟩ ← Soname.demand pe.elf.spliceRegionsDisjoint "original serialization writes overlap"
  let ⟨pre⟩ ← MovedParse.encoding? pe.elf (syncDtStrszInFile_eq_id _ a.before.coherent) sep
  let ⟨_,names⟩ ← marked (commandSectionNames pe.elf)
  let parts := FileTrailer.split src pe.elf
  let ⟨frame⟩ ← Soname.demand ((pe.elf.header.objType != 2 && pe.elf.header.objType != 3) = false ∧
    parts.body = src ∧ (parts.holes.filter (FileTrailer.hasData src)).isEmpty = true ∧
    bounded s = false ∧ (pathProgramReads src pe.elf).isEmpty = true ∧
    ¬ (pe.elf.dynamic.getD #[]).countP (·.isRpathish) > 1) "unsupported original file"
  let action ← changedAction src text pe
  return ⟨pe,a,⟨parsed,by
    obtain ⟨kind,full,holes,large,noReads,single⟩ := frame
    obtain ⟨next,reopened,model,valid⟩ := wire.parse_valid a originalValid pre edge.1 edge.2
    have typed : validateElfFile next.elf = .ok () := by simpa only [validateBytes,reopened] using valid
    intro dbg
    let cfg := options dest dbg
    have path : flagPathResult cfg (initialPathState src pe) text = .ok (.bytes (emit src a.words)) := by
      simp only [flagPathResult,initialPathState,ProgramEditSource.ofInput,if_neg single]
      exact wire.ordinary a (opts := cfg)
    have step := flag_path_step cfg text src _ pe next parsed reopened (Array.isEmpty_iff.mp noReads) rel path
    have ordinary := FittingOuter.ordinary (args text dest #[file]) cfg src pe _ s parsed names kind rfl rfl
      full holes ((action.actions cfg dest #[file]).trans step) rfl seen large next reopened typed
    subst out
    obtain ⟨t,opened,has,meaning,_,version,_,objects⟩ := facts
    obtain ⟨oa,ob,ra,rb,ab,_⟩ := os
    obtain ⟨elected,goal,effect⟩ := ready.facts seen check
    have arch' : (src[4]? == some 1 || src[5]? == some 2) = false := by rw [arch.1,arch.2.1]; rfl
    have policy := (check_observed check)
    obtain ⟨_,t',seen',_,policiesOk,_⟩ := policy
    obtain rfl := Option.some.inj (Except.ok.inj (seen'.symm.trans opened))
    refine ⟨s,t',seen,opened,changed,meaning,?_,versions,valid,rel,objects,⟨oa,ob,ra,rb,ab⟩,
      check,ordinary,fun w₀ w₁ read => ?_⟩
    · exact eq_of_beq policiesOk
    have low := publish text dest #[file] ⟨file⟩ cfg src _ s t' arch.1 arch.2.1 arch.2.2 changed
      ready.plain elected has opened (goal.trans (congrArg Except.ok meaning.symm)) version objects
      ⟨oa,ob,ra,rb,ab⟩ rel
    exact (preferred text dest #[file] cfg ⟨file⟩ src _ s arch' seen ordinary effect w₀ w₁ read).trans
      (congrFun low w₁)⟩⟩
end Patchelf.Research.FittingCommand
#print axioms Patchelf.Research.FittingCommand.qualifiedAll
