import CacheModePair
import DemandSupport
open Patchelf.Elf ClassView PathVersionNeeds CacheFitImage.TwoMode MappedPathSet
namespace PlainVersions

def emptyAt (z : α) (xs : List (Nat × List β)) :=
  xs.map fun (p,rs) => (p,rs.map fun _ => z)

abbrev NoUses (s : PathNameSource) :=
  ∀ w ∈ s.worlds, ∀ r ∈ w.2, r.uses.isEmpty = true
def noNeed (s : PathNameSource) := (needRows s).all (fun w => w.2.all Array.isEmpty)

/-- The payload's source reads can depend on the particular member. -/
private theorem mapSuccess (xs : List α) (f : α → Except String β) (g : α → β)
    (h : ∀ x ∈ xs, f x = .ok (g x)) : xs.mapM f = .ok (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.mapM_cons,List.map_cons,h x (by simp),
      ih (fun a ha => h a (by simp [ha])),bind,Except.bind,pure,Except.pure]

private theorem zipShape (xs : List α) (f : α → β) : xs.zip (xs.map f) = xs.map (fun x => (x,f x)) := by
  simpa only [List.map_id_fun] using (List.zip_map' (l:=xs) (f:=id) (g:=f))

private theorem noNeedAt (h : noNeed s=true) (w) (hw : w ∈ s.worlds) (r) (hr : r ∈ w.2) :
    (r.rows.filter (fun row => row.1 == 0x6ffffffe)).isEmpty = true := by
  simp only [noNeed,needRows,List.all_map,List.all_eq_true,Function.comp_apply] at h
  exact h w hw r hr

theorem raw (src : ByteArray) (s : PathNameSource) (sections : PathVersionNeeds.sections src s.view=.ok ds)
    (absent : noNeed s=true) :
    atSource src s = .ok (ds,emptyAt ([] : List Demand) s.worlds) := by
  unfold atSource
  rw [sections]
  suffices h : (s.worlds.mapM (fun (p,rs) => do return (p,← rs.mapM (role src s.view)))) = .ok (emptyAt ([] : List Demand) s.worlds) by rw [h]; rfl
  apply mapSuccess
  intro w hw
  obtain ⟨p,rs⟩ := w
  have hr := mapSuccess rs (role src s.view) (fun _ => ([] : List Demand)) (by
    intro r h
    have e := noNeedAt absent (p,rs) hw r h
    change (r.rows.filter (fun row => row.1 == 0x6ffffffe)).isEmpty = true at e
    simp [PathVersionNeeds.role,MappedRequirements.demandRows,e,bind,Except.bind,pure,Except.pure])
  dsimp only
  rw [hr]; rfl

theorem imports (src : ByteArray) (s : PathNameSource) (ds : List (List Demand)) (unused : NoUses s) :
    importsAt src s (ds,emptyAt ([] : List Demand) s.worlds) = .ok (emptyAt (#[] : Imports) s.worlds) := by
  unfold importsAt emptyAt
  rw [zipShape,List.mapM_map]
  apply mapSuccess
  intro w hw
  obtain ⟨p,rs⟩ := w
  dsimp only [Function.comp_apply]
  rw [zipShape,List.mapM_map]
  have hr := mapSuccess rs (fun r => roleImports src s.view r []) (fun _ => (#[] : Imports)) (by
    intro r h
    simp only [roleImports,unused (p,rs) hw r h,↓reduceIte]; rfl)
  simp only [Function.comp_def] 
  rw [hr]; rfl

private theorem shape {s t : PathNameSource} (x : α) (law : policies s = policies t) :
    emptyAt x s.worlds = emptyAt x t.worlds := by
  simpa only [policies,emptyAt,List.map_map,Function.comp_def] using congrArg (emptyAt x) (congrArg Prod.snd law)

theorem check (left : PathVersionNeeds.sections src s.view = .ok ds)
    (right : PathVersionNeeds.sections out t.view = .ok ds) (law : policies s=policies t)
    (absent : noNeed s=true) (fresh : noNeed t=true) (oldUses : NoUses s) (newUses : NoUses t) :
    PathVersionNeeds.check src s out t = .ok () := by
  have ha := raw src s left absent
  have hb := raw out t right fresh
  have ia := imports src s ds oldUses
  have ib := imports out t ds newUses
  rw [←shape ([] : List Demand) law] at hb ib
  rw [←shape (#[] : Imports) law] at ib
  unfold PathVersionNeeds.check
  split
  · rfl
  · simp [ha,hb,compareReadings,ia,ib,need,bind,Except.bind,pure,Except.pure]
end PlainVersions
