import OrdinaryCache
import ValidatedSuffix
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI
namespace Patchelf.Elf.ResolutionCache.Phases
open OriginalComparison.ForceCLI Projection
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

theorem commonNotes (header : view dst = .ok v) (observed : v.noteMeanings dst = .ok val) :
    retainedNotes dst = .ok (kept val) ∧ (NoteFrame.common (kept val)).check dst = .ok () := by
  have result : retainedNotes dst = .ok (kept val) := by
    simp [retainedNotes,header,observed,kept,bind,Except.bind,pure,Except.pure]
  refine ⟨result,?_⟩
  simp [NoteFrame.check,checkRetainedNotes,result,bind,Except.bind,pure,Except.pure]

structure FullOutput (src text : ByteArray) (pe : ParsedElf) (dest : String) (files : Array String) where
  parseOriginal : parse src = .ok pe
  a : Actions (FileTrailer.split src pe.elf).body text pe dest files
  b : Ready src pe.elf
  words : b.x.val = a.a.x.val
  noteWords : NoteEdit (emit src b.x.val) a.f.plan.words b.v
  shtFrame : Licensed (emit src b.x.val) a.f.plan.words [b.v.sht]
  requested : ∀ debug, ordinaryPathOutput (args text dest files) (singleOptions dest debug) src true =
    pure (emit (emit src b.x.val) a.f.plan.words)
  parsed : parse (emit (emit src b.x.val) a.f.plan.words) = .ok a.f.validation.pe
  valid : validateBytes (emit (emit src b.x.val) a.f.plan.words) = .ok ()

private def takeResult (x : Except ε α) : Option {v // x=.ok v} :=
  match x with | .ok v => some ⟨v,rfl⟩ | .error _ => none

def fullOutput (src text : ByteArray) (dest : String) (files : Array String) :
    Option ((pe : ParsedElf) × FullOutput src text pe dest files) := do
  let ⟨pe,orig⟩ ← takeResult (parse src)
  let ⟨_,names⟩ ← takeResult (commandSectionNames pe.elf)
  let ⟨some roles,source⟩ ← takeResult (pathNameSource src) | none
  let parts := FileTrailer.split src pe.elf
  let a ← actionFacts parts.body text pe dest files
  let b ← sourceReady src pe.elf
  let ws := a.f.plan.words ++ a.a.x.val
  let out := emit src ws
  let clean := emit src b.x.val
  let q ← noteEdit? clean a.f.plan.words b.v
  if h : b.x.val = a.a.x.val ∧ kept b.after = kept a.a.after ∧
    (pe.elf.header.objType != 2 && pe.elf.header.objType != 3)=false ∧
    (MappedPathSet.supported roles=false ∨ MappedPathSet.bounded roles=false) ∧
    parts.body.size ≤ src.size ∧ Licensed clean a.f.plan.words [b.v.sht] then
    have base : parse (emit parts.body ws) = .ok a.f.validation.pe := by
      rw [← emit_join];exact a.f.validation.result
    let ⟨restore⟩ ← restoreOriginal src pe ws a.f.validation.pe base
    let ⟨pass,valid⟩ ← validatedSuffix src parts.body ws a.f.validation.pe base a.f.validation.validation
    have eq : emit clean a.f.plan.words = out := by dsimp [out,ws,clean];rw [emit_join,h.1]
    have observed : b.v.noteMeanings (emit clean a.f.plan.words)=.ok b.after :=
      q.values.2.1.trans b.realize.2.2.2
    have note := (commonNotes q.values.1 observed).2
    have nr : (NoteFrame.common (kept a.a.after)).check out = .ok () := by rw [← eq,← h.2.1];exact note
    have rr : FileTrailer.restore src pe.elf parts (emit (emit parts.body a.a.x.val) a.f.plan.words) = .ok out := by
      rw [emit_join];exact restore
    have ordinary := fun debug => ordinary_cache debug src text out dest files pe a roles orig names h.2.2.1 source h.2.2.2.1 rr
      h.2.2.2.2.1 (by simp [out]) nr valid
    return ⟨pe,orig,a,b,h.1,q,h.2.2.2.2.2,(fun debug => eq ▸ ordinary debug),eq ▸ pass,eq ▸ valid⟩
  none
end Patchelf.Elf.ResolutionCache.Phases
