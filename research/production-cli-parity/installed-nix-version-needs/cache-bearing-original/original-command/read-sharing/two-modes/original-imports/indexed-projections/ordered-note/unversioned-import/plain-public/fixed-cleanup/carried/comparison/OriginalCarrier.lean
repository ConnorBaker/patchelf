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
structure BareOutput (force : Bool) (src text : ByteArray) (pe : ParsedElf) (dest : String) (files : Array String) where
  parseOriginal : parse src = .ok pe
  a : Actions force (FileTrailer.split src pe.elf).body text pe dest files
  b : ResolutionCache.Phases.Ready src pe.elf
  words : b.x.val = a.a.x.val
  noteWords : NoteEdit (emit src b.x.val) a.f.words b.v
  shtFrame : Licensed (emit src b.x.val) a.f.words [b.v.sht]
  requested : ∀ debug, ordinaryPathOutput (args text dest files force) (options dest debug force) src true =
    pure (emit (emit src b.x.val) a.f.words)
  parsed : parse (emit (emit src b.x.val) a.f.words) = .ok a.f.validation.pe
  valid : validateBytes (emit (emit src b.x.val) a.f.words) = .ok ()
def forget {force src text pe dest files} (q : FullOutput force src text pe dest files) : BareOutput force src text pe dest files :=
  ⟨q.parseOriginal,q.a,q.b,q.words,q.noteWords,q.shtFrame,q.requested,q.parsed,q.valid⟩
def eraseResult {force src text dest files}
    (p : {p : (pe : ParsedElf) × FullOutput force src text pe dest files // Licensed src (p.2.a.f.words++p.2.b.x.val) []}) :
    {p : (pe : ParsedElf) × BareOutput force src text pe dest files // Licensed src (p.2.a.f.words++p.2.b.x.val) []} :=
  ⟨⟨p.val.1,forget p.val.2⟩,p.property⟩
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
private theorem bind_map_eq {x : Option α} {f : α → Option β} {g : α → Option γ} {c : β → γ}
    (h : ∀ a, (f a).map c = g a) : (x >>= f).map c = x >>= g := by cases x with
  | none => rfl
  | some a => exact h a
attribute [local irreducible] parse commandSectionNames actionSource sourceReady licensedNotes restoreOriginal validatedSuffix CachedCleanup.fixed
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
theorem erase_build {force producer src text dest files} :
  (licensedBuild force producer src text dest files).map eraseResult = bareBuild force producer src text dest files := by
  unfold licensedBuild bareBuild
  apply bind_map_eq
  rintro ⟨pe,orig⟩
  apply bind_map_eq
  rintro ⟨_,names⟩
  apply bind_map_eq
  rintro ⟨_ | roles,source⟩
  · rfl
  apply bind_map_eq
  intro a
  apply bind_map_eq
  intro b
  apply bind_map_eq
  rintro ⟨q,cert⟩
  by_cases hh : b.x.val = a.a.x.val ∧ ResolutionCache.Projection.kept b.after = ResolutionCache.Projection.kept a.a.after ∧
      (pe.elf.header.objType != 2 && pe.elf.header.objType != 3)=false ∧
      (FileTrailer.split src pe.elf).body.size ≤ src.size ∧ Licensed src b.x.val (a.f.words.map Prod.fst) ∧ Licensed src a.f.words [b.v.sht]
  · simp only [dif_pos hh]
    apply bind_map_eq
    rintro ⟨restore⟩
    apply bind_map_eq
    rintro ⟨pass,valid⟩
    apply bind_map_eq
    rintro ⟨cleaned⟩
    rfl
  · simp only [dif_neg hh]; rfl
end CacheFitImage.TwoMode
#print axioms CacheFitImage.TwoMode.erase_build
