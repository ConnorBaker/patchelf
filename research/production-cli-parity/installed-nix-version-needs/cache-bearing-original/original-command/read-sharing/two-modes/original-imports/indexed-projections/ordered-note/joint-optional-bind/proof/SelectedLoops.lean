import VersionStepCorrection
open Patchelf.Elf ClassView StoredNeeded MappedRequirements MappedPathSet
namespace CacheFitImage
def worldFromNew (src : ByteArray) (ws : Words) (v : View) (w : Nat × List PathNameRole) (acc : List Span) :
    Except String {next // stepWorld (rawStep (emit src ws) v) w acc=.ok (.yield next)} := do
  let ⟨next,h⟩ ← CacheRoles.sourceLoop _ (stepFromNew src ws v) w.2 acc
  return ⟨next,by simp only [stepWorld,h,bind,Except.bind,pure,Except.pure]⟩

def versionSpansNew (src : ByteArray) (ws : Words) (t : PathNameSource) (initial : List (List (List Span)))
    (h : PathVersionNeeds.sectionsWith versionNameSpans (emit src ws) t.view=.ok initial) :
    Except String {reads // versionResources (emit src ws) t=.ok reads} := do
  let ⟨reads,eqn⟩ ← CacheRoles.sourceLoop _ (worldFromNew src ws t.view) t.worlds initial.flatten.flatten
  return ⟨reads,by rw [versionSteps,h]; exact eqn⟩

end CacheFitImage
