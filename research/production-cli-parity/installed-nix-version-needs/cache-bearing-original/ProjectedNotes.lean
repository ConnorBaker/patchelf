import CacheProjection
namespace Patchelf.Elf.ResolutionCache.Projection
open ClassView StoredNeeded

def observe (v : View) (areas : List RuntimeNoteArea) (bytes : Span → ByteArray) :
    Except String (Array (List NoteMeaning)) := do
  let mut observed : Array (Option (List NoteMeaning)) := Array.replicate v.segments.size none
  for a in areas do
    let b := bytes a.area
    let notes ← recordsIn v.format a b fun kind _ name desc => some (kind,name.bytes b,desc.bytes b)
    if let some previous := observed[a.segment]! then
      need (previous == notes) "retained NOTE meanings depend on the loader page size"
    observed := observed.set! a.segment (some notes)
  return observed.map (·.getD [])

def notes (src : ByteArray) (ws : Words) : Except String (Array (List NoteMeaning)) := do
  let v ← table src ws
  let areas ← runtimeNoteAreas v src.size (fun i => field src ws v.format v.format.program (v.phBase i))
  observe v areas (window src ws)

theorem observed (src : ByteArray) (v : View) :
    v.noteMeanings src = (do
      let areas ← runtimeNoteAreas v src.size (fun i => v.format.field src v.format.program (v.phBase i))
      observe v areas (·.bytes src)) := by rfl

theorem notes_eq (enough : 64 ≤ src.size) (valid : Licensed src ws []) :
    (do let v ← view (emit src ws); v.noteMeanings (emit src ws)) = notes src ws := by
  have fields (f : Format) (schema : Schema) (base : Nat) : f.field (emit src ws) schema base = field src ws f schema base := funext (field_eq valid f schema base)
  simp only [notes,observed,view_eq enough valid,emit_size,fields,window_eq valid]

def kept (groups : Array (List NoteMeaning)) : RetainedNotes :=
  groups.toList.filterMap fun rows =>
    let rest := rows.filter fun (kind,name,_) => !(kind == nixCacheNoteType.toNat && name == nixCacheOwner)
    if rest.isEmpty then none else some rest

theorem retained (enough : 64 ≤ src.size) (valid : Licensed src ws []) :
    retainedNotes (emit src ws) = (notes src ws).map kept := by
  rw [← notes_eq enough valid]
  cases h : view (emit src ws) with
  | error e => simp [retainedNotes,h,bind,Except.bind,Except.map]
  | ok v =>
    cases k : v.noteMeanings (emit src ws) <;>
      simp [retainedNotes,h,k,bind,Except.bind,pure,Except.pure,Except.map,kept]

end Patchelf.Elf.ResolutionCache.Projection
#print axioms Patchelf.Elf.ResolutionCache.Projection.retained
