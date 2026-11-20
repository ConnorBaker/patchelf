import PlainStage
import SameSlot
import ActualClass
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI ResolutionCache.Phases ResolutionCache.Projection
open OriginalComparison CacheFitImage
namespace CacheFitImage.TwoMode
attribute [local irreducible] flagPathResult validateBytes emit Licensed PlainForce.Plan.writes PlainForce.Plan.output

def plainPhase (force : Bool) : Phase force := fun src text dest a mid _ => do
  let clean := emit src a.x.val
  let frame := NoteFrame.common (kept a.after)
  let some p := PlainForce.acquire clean text mid.elf | throw "no exclusive unversioned spelling"
  let ⟨stage,⟨ws⟩⟩ ← plainStage force src text dest a mid p
  if f : force = true then
    let c ← conversionFrom src text a.x.val a.v a.valid ((view_eq a.enough a.valid).trans a.model)
    let rows := (mid.elf.dynamic.getD #[]).filter (·.isRpathish)
    let ⟨conv⟩ ← Research.Soname.demand ((decide (rows.size>1) || rows.any fun r => r.tag != .rpath &&
      (mid.elf.dynstr.bind (·.lookup r.value.toNat)).any (fun old => text.size ≤ old.size))=true) "no unversioned conversion"
    let ⟨order,upper,skip⟩ ← Research.Soname.demand (p.lo ≤ p.hi ∧ p.strings.offset.val+p.hi < clean.size ∧
      (p.row.tag == DynTag.rpath) = false) "conversion source coordinates"
    return ⟨stage,⟨fun debug => by
      have result := p.forced (opts:=options dest debug force) (st:=cachedState clean mid frame) c f rfl conv
      have full := p.asWrites (options dest debug force) order upper (by simp only [options,f,↓reduceIte,skip,Bool.false_eq_true,false_implies])
      exact result.trans (congrArg (fun b => Except.ok (ε:=CliError) (RunResult.bytes b)) (full.trans (congrArg (emit clean) ws.symm)))⟩⟩
  else
    have unforced : force = false := Bool.eq_false_iff.mpr f
    (by
      subst force
      exact do
        let proof ← OrdinaryFitting.SourceClass.Derived.ordinary src text dest a mid p stage ws
        return ⟨stage,proof⟩)
end CacheFitImage.TwoMode
#print axioms CacheFitImage.TwoMode.plainPhase
