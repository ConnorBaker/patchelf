import LiveBuild
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI ResolutionCache.Phases
namespace CacheFitImage.TwoMode
private def Refines (old new : Option α) := ∀ v, old = some v → new = some v
private theorem refineBind {x : Option α} {f g : α → Option β}
    (sub : ∀ a, Refines (f a) (g a)) : Refines (x >>= f) (x >>= g) := by
  cases x with
  | none => intro _ impossible; cases impossible
  | some a => exact sub a
private theorem refineSame (x : Option α) : Refines x x := fun _ h => h
private theorem fromLive {src before ws} {valid : Licensed src ws []} {v : View}
    {viewOut : view (emit src ws) = .ok v} {f : PLift _ → Option α} :
    Refines ((CleanupProof.Live.qualify src before ws valid v viewOut).toOption >>= f)
      (CachedCleanup.fixed src before (emit src ws) >>= f) := by
  cases z : CleanupProof.Live.qualify src before ws valid v viewOut with
  | error _ => intro _ hn; cases hn
  | ok h => rw [CachedCleanup.accepts h.down]; exact refineSame _
attribute [local irreducible] pathNameSource parse commandSectionNames actionSource sourceReady licensedNotes restoreOriginal validatedSuffix CachedCleanup.fixed CleanupProof.Live.qualify
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem sourceBuild_accepts {force : Bool} {producer : Phase force} {src text : ByteArray} {dest files} :
    ∀ p, sourceBuild force producer src text dest files = some p →
      licensedBuild force producer src text dest files = some p := by
  change Refines _ _
  unfold sourceBuild licensedBuild
  apply refineBind
  rintro ⟨pe, parsed⟩
  apply refineBind
  rintro ⟨_, names⟩
  apply refineBind
  intro roles
  rcases roles with ⟨_ | roles, opened⟩
  · exact refineSame _
  apply refineBind
  intro a
  apply refineBind
  intro b
  apply refineBind
  rintro ⟨q,cert⟩
  by_cases hh : b.x.val = a.a.x.val ∧ ResolutionCache.Projection.kept b.after = ResolutionCache.Projection.kept a.a.after ∧
      (pe.elf.header.objType != 2 && pe.elf.header.objType != 3)=false ∧
      (FileTrailer.split src pe.elf).body.size ≤ src.size ∧ Licensed src b.x.val (a.f.words.map Prod.fst) ∧ Licensed src a.f.words [b.v.sht]
  · simp only [dif_pos hh]
    apply refineBind
    rintro ⟨restore⟩
    apply refineBind
    rintro ⟨pass,valid⟩
    exact fromLive
  · simp only [dif_neg hh]
    exact refineSame _
end CacheFitImage.TwoMode
#print axioms CacheFitImage.TwoMode.sourceBuild_accepts
