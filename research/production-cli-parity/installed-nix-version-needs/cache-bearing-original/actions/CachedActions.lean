import SourceResume
import PathAfterDrop
import FittingStage
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.CLI
namespace Patchelf.Elf.ResolutionCache.Phases
open Projection OriginalComparison.ForceCLI Research.FreshPath

structure Actions (src text : ByteArray) (pe : ParsedElf) (dest : String) (files : Array String) where
  a : Ready src pe.elf
  mid : ParsedElf
  f : FittedStage (emit src a.x.val) text dest mid
  result : ∀ debug, (flagRunActions (args text dest files) (singleOptions dest debug) true).run (initialPathState src pe) =
    pure ((),cachedState (emit (emit src a.x.val) f.plan.words) f.validation.pe (.common (kept a.after)))

def actionFacts (src text : ByteArray) (pe : ParsedElf) (dest : String) (files : Array String) :
    Option (Actions src text pe dest files) := do
  let a ← sourceReady src pe.elf
  let ⟨mid,parsed⟩ ← typedReadSource src a.x.val a.valid a.enough pe.elf pe.isValid a.n
  let clean := emit src a.x.val
  let grp := kept a.after
  let f ← (fittingStage clean text dest mid).toOption
  let c ← conversion clean text
  let ⟨rp,hr⟩ ← (peek "runpath" (Run.dynStrings pe.elf .runpath)).toOption
  let ⟨op,ho⟩ ← (peek "rpath" (Run.dynStrings pe.elf .rpath)).toOption
  if yes : ((pe.elf.findIdxByName ".dynamic".toUTF8).bind (pe.elf.sections[·]?)).any
      (·.type == Layout.ShType.SHT_NOBITS)=false ∧
      (rp.getLast?.orElse (fun _ => op.getLast?) != some text)=true ∧ text.isEmpty=false ∧ (pathProgramReads src pe.elf).isEmpty=true then
    have drop := a.drop parsed (Array.isEmpty_iff.mp yes.2.2.2)
    have pb {α β : Type} (x : α) (k : α → IO β) : ((pure x : IO α) >>= k) = k x := rfl
    have d : flagDropResolutionCache.run (initialPathState src pe) = pure ((),cachedState clean mid (.common grp)) := by
      simpa [cachedState,clean,grp] using drop
    return ⟨a,mid,f,by
      intro debug
      let plan : OriginalComparison.Source (singleOptions dest debug) clean text mid.elf := {f.plan with schedule := f.plan.schedule}
      have call := owned_dispatch (singleOptions dest debug) dest files src text pe yes.1 hr ho yes.2.1 yes.2.2.1
      have written := c.ordinary (st:=cachedState clean mid (.common grp)) (opts:=singleOptions dest debug) rfl rfl plan f.chosen
      have step := after_drop clean _ text mid f.validation.pe (.common grp) (singleOptions dest debug)
        f.changed f.validation.result f.relocation written
      exact call.trans (by simp only [StateT.run_bind,d,pb]; exact step)⟩
  none
end Patchelf.Elf.ResolutionCache.Phases
