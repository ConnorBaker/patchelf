import CachedActions
import RestoreOriginal
import NoteEditFrame
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.CLI
namespace Patchelf.Elf.ResolutionCache.Phases
open Projection
deriving instance DecidableEq for ClassView.Section,Segment,View
private def takeValue (x : Except String α) : Option {v // x=.ok v} :=
  match x with | .ok v => some ⟨v,rfl⟩ | .error _ => none

def noteEdit? (src : ByteArray) (ws : Words) (v : View) : Option (NoteEdit src ws v) := do
  let ⟨xs,areas⟩ ← takeValue (runtimeNoteAreas v src.size (fun i => v.format.field src v.format.program (v.phBase i)))
  let ⟨v',head⟩ ← takeValue (table src ws)
  let ⟨ys,frame⟩ ← takeValue (runtimeNoteAreas v src.size (fun i => field src ws v.format v.format.program (v.phBase i)))
  if h : Licensed src ws [] ∧ 64≤src.size ∧ v'=v ∧ ys=xs ∧ ∀ a∈xs, Licensed src ws [a.area] then
    return ⟨h.1,h.2.1,h.2.2.1 ▸ head,xs,areas,h.2.2.2.1 ▸ frame,h.2.2.2.2⟩
  none
end Patchelf.Elf.ResolutionCache.Phases
