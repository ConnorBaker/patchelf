import CacheModePlan
import CacheModeChoose
import CacheModeActions
import CacheModeOrdinary
import NoteThroughFitting
import CacheOutput
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI ResolutionCache.Phases
open OriginalComparison.ForceCLI ResolutionCache.Projection
namespace CacheFitImage.TwoMode
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
attribute [local irreducible] pathNameSource
abbrev BareOutput (force : Bool) (src text : ByteArray) (pe : ParsedElf) (dest : String) (files : Array String) :=
  FullOutput force src text pe dest files
private def oldTake (x : Except ε α) : Option {v // x=.ok v} :=
  match x with | .ok v => some ⟨v,rfl⟩ | .error _ => none

def bareBuild (force : Bool) (producer : Phase force) (src text : ByteArray) (dest : String) (files : Array String) :
    Option {p : (pe : ParsedElf) × BareOutput force src text pe dest files // Licensed src (p.2.a.f.words ++ p.2.b.x.val) []} := do
  let ⟨pe,orig⟩ ← oldTake (parse src)
  let ⟨_,names⟩ ← oldTake (commandSectionNames pe.elf)
  let ⟨some roles,source⟩ ← oldTake (pathNameSource src) | none
  let parts := FileTrailer.split src pe.elf
  let a ← (actionSource force producer parts.body text pe dest files).toOption
  let b ← sourceReady src pe.elf
  let ws := a.f.words ++ a.a.x.val
  let out := emit src ws
  let clean := emit src b.x.val
  let ⟨q,cert⟩ ← (licensedNotes src b a.f.words).toOption
  if h : b.x.val = a.a.x.val ∧ kept b.after = kept a.a.after ∧
    (pe.elf.header.objType != 2 && pe.elf.header.objType != 3)=false ∧
    parts.body.size ≤ src.size ∧ Licensed src b.x.val (a.f.words.map Prod.fst) ∧ Licensed src a.f.words [b.v.sht] then
    have base : parse (emit parts.body ws) = .ok a.f.validation.pe := by
      rw [← emit_join];exact a.f.validation.result
    let ⟨restore⟩ ← restoreOriginal src pe ws a.f.validation.pe base
    let ⟨pass,valid⟩ ← validatedSuffix src parts.body ws a.f.validation.pe base a.f.validation.validation
    have eq : emit clean a.f.words = out := by dsimp [out,ws,clean];rw [emit_join,h.1]
    have observed : b.v.noteMeanings (emit clean a.f.words)=.ok b.after :=
      q.values.2.1.trans b.realize.2.2.2
    have note := (commonNotes q.values.1 observed).2
    have nr : (NoteFrame.common (kept a.a.after)).check out = .ok () := by rw [← eq,← h.2.1];exact note
    have rr : FileTrailer.restore src pe.elf parts (emit (emit parts.body a.a.x.val) a.f.words) = .ok out := by
      rw [emit_join];exact restore
    let ⟨cleaned⟩ ← CachedCleanup.fixed src roles out
    have ordinary := fun debug => ordinary_cache debug src text out dest files pe a roles orig names h.2.2.1 source cleaned rr
      h.2.2.2.1 (by simp [out]) nr valid
    return ⟨⟨pe,orig,a,b,h.1,q,secondLicense h.2.2.2.2.1 h.2.2.2.2.2,(fun debug => eq ▸ ordinary debug),eq ▸ pass,eq ▸ valid⟩,cert⟩
  none
set_option maxHeartbeats 1000000
attribute [local irreducible] parse actionSource sourceReady validatedSuffix licensedNotes CachedCleanup.fixed
theorem bare_is_original : @bareBuild = @licensedBuild := rfl
end CacheFitImage.TwoMode
