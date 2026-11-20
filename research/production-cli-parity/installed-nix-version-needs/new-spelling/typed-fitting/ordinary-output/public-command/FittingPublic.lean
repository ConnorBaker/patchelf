import FittingAtState
import FitCheck
import FittingPublish
import PublicationFacts
import FittingOS
import FittingOccurrence
import ValidSlot
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.CLI
namespace Patchelf.Research.FittingCommand
open FittingSlot FreshPath MappedPathSet VersionSupport

def options (dest : String) (dbg : Bool) : Options := {outputPath := some ⟨dest⟩, debug := dbg}

def Public (src text out : ByteArray) (file dest : String) (dbg : Bool) : Prop :=
  ∃ s t, pathNameSource src = .ok (some s) ∧ pathNameSource out = .ok (some t) ∧
    src ≠ out ∧ normalize t.meaning = setMeaning s.meaning text false ∧ policies t = policies s ∧
    VersionReads src out s ∧ validateBytes out = .ok () ∧ retainRuntimeRelocations src out = .ok () ∧
    (∃ a b, initialObjectsAt src s = .ok a ∧ initialObjectsAt out t = .ok b ∧ (a == b) = true) ∧
    (∃ a b, osPathPayloads src = .ok a ∧ osPathPayloads out = .ok b ∧ (a == b) = true) ∧
    MappedPathSet.check src s text false out = .ok out ∧
    ordinaryPathOutput (args text dest #[file]) (options dest dbg) src true = pure out ∧
    ∀ w₀ w₁ : Void IO.RealWorld, IO.FS.readBinFile ⟨file⟩ w₀ = .ok src w₁ →
      flagFile (args text dest #[file]) (options dest dbg) ⟨file⟩ w₀ =
        (do output ⟨dest⟩ out; warning src out) w₁

private theorem unique_bytes {a b : ByteArray}
    (h : (Except.ok (RunResult.bytes a) : Except CliError _) = .ok (.bytes b)) : a = b :=
  RunResult.bytes.inj (Except.ok.inj h)

def qualified (src text : ByteArray) (file dest : String) (dbg := false) :
    Except String ((pe : ParsedElf) × (a : Accepted src text pe.elf false) ×
      PLift (parse src = .ok pe ∧ Public src text (emit src a.words) file dest dbg)) := do
  let opts := options dest dbg
  let ⟨pe,p⟩ ← marked ((parse src).mapError reprStr)
  have parsed : parse src = .ok pe := by cases h : parse src <;> simp_all [Except.mapError]
  let some a := original src text pe.elf false | throw "outside original fitting family"
  let some ⟨wire⟩ := physical a | throw "unsupported slot geometry"
  let ⟨(s,out),seen,body,check,changed,versions⟩ ← VersionSupport.Fitting.checked src text pe.elf opts
  have eq : out = emit src a.words := unique_bytes (body.symm.trans (wire.ordinary a (opts := opts)))
  let facts := VersionSupport.Fitting.publication_facts seen changed check
  have rel : retainRuntimeRelocations src (emit src a.words) = .ok () := by
    obtain ⟨_,_,_,_,_,_,kept,_⟩ := facts; exact eq ▸ kept
  let ⟨next,model,reopened,step⟩ ← a.resume opts pe parsed wire rel
  let ⟨ordinary⟩ ← FittingOuter.atState opts dest #[file] src text pe a next parsed model reopened step
  let ⟨os⟩ ← FittingOS.qualify src a.words
  let ⟨arch⟩ ← Soname.demand (src[4]? = some 2 ∧ src[5]? = some 1 ∧ src[18]? = some 183) "ELF64 little AArch64"
  let ⟨ready⟩ ← occurrenceReady s text
  let some ⟨originalValid⟩ := originalValidation pe.elf | throw "original ELF validation"
  let ⟨edge⟩ ← Soname.demand (a.typed.dynstr.bytes[0]? = some 0 ∧ 0 < a.start) "reserved string index zero"
  have valid : validateBytes (emit src a.words) = .ok () :=
    FittingOuter.valid_model _ next reopened (model ▸ a.valid_fit originalValid edge.1 edge.2)
  return ⟨pe,a,⟨parsed,by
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
    have low := publish text dest #[file] ⟨file⟩ opts src _ s t' arch.1 arch.2.1 arch.2.2 changed
      ready.plain elected has opened (goal.trans (congrArg Except.ok meaning.symm)) version objects
      ⟨oa,ob,ra,rb,ab⟩ rel
    exact (preferred text dest #[file] opts ⟨file⟩ src _ s arch' seen ordinary effect w₀ w₁ read).trans
      (congrFun low w₁)⟩⟩
end Patchelf.Research.FittingCommand
#print axioms Patchelf.Research.FittingCommand.qualified
