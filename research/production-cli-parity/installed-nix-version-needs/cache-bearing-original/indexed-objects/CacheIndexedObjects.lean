import CacheObjectWorlds
open Patchelf.Elf ClassView StoredNeeded MappedPathSet VersionSupport
namespace CacheObject
private local instance : DecidableEq Format := fun ⟨a,b⟩ ⟨c,d⟩ => if h : a=c ∧ b=d then isTrue (by cases h; congr) else isFalse (by intro eq; cases eq; exact h ⟨rfl,rfl⟩)
def shift (note : Nat) (m : InitialObjectMeaning) : InitialObjectMeaning :=
  (m.1.map (fun (i,rest) => (adjust note i,rest)), m.2.map (shiftWorld note))

private theorem linkedValues (p : LocationPlan src ws n s u) :
    (p.objects.map (relocate n)).map (fun obj => (obj.table,obj.symbol,obj.file.map (·.bytes (emit src ws)))) =
    (p.objects.map (fun obj => (obj.table,obj.symbol,obj.file.map (·.bytes src)))).map
      (fun (i,v) => (adjust n i,v)) := by
  simp only [List.map_map]
  apply List.map_congr_left
  intro o ho
  cases h : o.file with
  | none => simp [relocate,h,adjust]
  | some area =>
    simp only [Function.comp_apply,relocate,h,Option.map_some,adjust,emit_read (s := area) (p.fileReads o ho area h) (by simp)]

structure SourcePlan (src : ByteArray) (ws : Words) (note : Nat) (s u : PathNameSource) where
  locations : LocationPlan src ws note s u
  format : u.view.format = s.view.format
  nworlds : s.worlds.length = u.worlds.length
  frames : ∀ p ∈ s.worlds.zip u.worlds, Frame src ws s u.view locations.objects p.1 p.2

theorem SourcePlan.result (p : SourcePlan src ws n s u) (t : PathNameSource)
    (view : t.view = u.view) (linked : t.linked.map (·.extent) = u.linked.map (·.extent))
    (keys : objectWorldKeys t = objectWorldKeys u) :
    initialObjectsAt (emit src ws) t = (initialObjectsAt src s).map (shift n) := by
  let loc := p.locations
  have old := loc.old
  obtain ⟨read,structured⟩ := loc.fresh t view linked (objectWorldExtents _ _ keys)
  have worlds := mapM_across s.worlds u.worlds t.worlds worldKey (readWorld src s loc.objects)
    (readWorld (emit src ws) t (loc.objects.map (relocate n))) (shiftWorld n) p.nworlds keys (fun pair hp z key =>
      world_eq n t (view ▸ p.format) (view ▸ p.frames pair hp) key loc.fileReads)
  have fits : ∀ obj ∈ loc.objects, obj.file.all (·.within src.size) = true := by
    intro o ho
    cases hf : o.file with
    | none => rfl
    | some a =>
      have bound := ((loc.fileReads o ho a hf).2 a (by simp)).1
      simpa [Span.within] using bound
  let guardAll (xs : List ObjectLocation) (len : Nat) : Except String PUnit :=
    forIn xs PUnit.unit fun obj _ => do
      need (obj.file.all (·.within len)) "object outside source file"
      pure (ForInStep.yield PUnit.unit)
  have pass (xs : List ObjectLocation) (len : Nat) (h : ∀ o ∈ xs, o.file.all (·.within len) = true) :
      guardAll xs len = .ok ⟨⟩ := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have head := h x (by simp)
      have tail := ih (fun o ho => h o (by simp [ho]))
      simpa only [guardAll,List.forIn_cons,head,need,↓reduceIte,pure,Except.pure,bind,Except.bind] using tail
  have g1 := pass loc.objects src.size fits
  have g2 := pass (loc.objects.map (relocate n)) (emit src ws).size (by
    intro o mem
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    simpa [relocate] using fits x hx)
  unfold initialObjectsAt
  rw [old,read]
  have whole (b : ByteArray) (r : PathNameSource) (os : List ObjectLocation) :
      (r.worlds.mapM fun (page,rr) => do
        let vs ← rr.mapM fun role => do
          let decl ← objectValues r.view b role.layers os
          let act ← runtimeObjectValues b r role
          return (decl,act)
        return (page,vs)) = r.worlds.mapM (readWorld b r os) := by
    apply mappedEq
    intro w _
    cases w
    rfl
  dsimp only [guardAll] at g1 g2
  simp only [bind,Except.bind] at g1 g2 worlds whole ⊢
  simp only [g1,g2,whole,worlds,linkedValues loc,structured]
  cases s.worlds.mapM (readWorld src s loc.objects) <;> simp [Except.map,shift,List.map_append,List.map_map,adjust,Function.comp_def,pure,Except.pure]

def sourcePlan (src : ByteArray) (ws : Words) (valid : Licensed src ws []) (n : Nat) (s u : PathNameSource) :
    Except String (SourcePlan src ws n s u) := do
  let one ← licensedCell src ws
  let loc ← locations src ws valid n s u one
  if h : u.view.format = s.view.format ∧ s.worlds.length = u.worlds.length then
    let ⟨frames⟩ ← allFacts (fun p : World × World => worldPlan src ws s u.view loc.objects one p.1 p.2) (s.worlds.zip u.worlds)
    return ⟨loc,h.1,h.2,frames⟩
  else throw "incompatible source object encoding or page count"
end CacheObject
#print axioms CacheObject.SourcePlan.result
