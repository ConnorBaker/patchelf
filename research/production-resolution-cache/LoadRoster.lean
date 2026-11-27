import ElfTheory.NeededRead
import ElfTheory.LoadMapping
import Editor.ResolutionView
import Batteries.Tactic.OpenPrivate

namespace LoadRoster
open Editor.Header Editor.ResolutionNote ElfTheory
open private originAt from Editor.ResolutionView
open private touching from ElfTheory.NeededRead

/-- ELF mapping and coverage read LOAD entries in their original order. -/
def loads (ps : Array Entry) := ps.filter (·.kind == 1)

private theorem compatible_loads (ps : Array Entry) (q : Nat) :
    compatible (loads ps) q = compatible ps q := by
  simp only [compatible,loads,Array.all_filter]
  congr 1
  funext p
  by_cases h : p.kind = 1 <;> simp [h]

private theorem owner_loads (ps : Array Entry) (q va : Nat) :
    pageOwner (loads ps) q va = pageOwner ps q va := by
  simp only [pageOwner,loads,Array.findRev?_eq_find?_reverse,← Array.filter_reverse,Array.find?_filter]
  congr 1
  funext p
  by_cases h : p.kind = 1 <;> simp [h]

theorem compatible_eq (h : loads ps = loads qs) : compatible ps = compatible qs := by
  funext q
  rw [← compatible_loads ps q,h,compatible_loads]

theorem pages_eq (h : loads ps = loads qs) : filePagesWith ps = filePagesWith qs := by
  have owners : pageOwner ps = pageOwner qs := by
    funext q va
    rw [← owner_loads ps q va,h,owner_loads]
  funext page flags off va len
  simp only [filePagesWith,filePage?,owners]

theorem covered_eq (h : loads ps = loads qs) (p : Entry) : covered ps p = covered qs p := by
  simpa only [covered,loads,Array.any_filter] using congrArg
    (fun (xs : Array Entry) => xs.any fun l => (Area.mk l.va l.extent).covers ⟨p.va,p.extent⟩) h

private theorem search_loads (ps : Array Entry) (f : Entry → Option α)
    (skip : ∀ p : Entry, p.kind ≠ 1 → f p = none) :
    (loads ps).findSome? f = ps.findSome? f := by
  rcases ps with ⟨xs⟩
  simp only [loads,List.filter_toArray,← Array.findSome?_toList]
  induction xs with
  | nil => rfl
  | cons p tail ih =>
    by_cases h : p.kind = 1 <;> simp [h,List.findSome?,skip,ih]

theorem origin_eq (h : loads ps = loads qs) (n : Nat) (p : Entry) (q : Nat) :
    originAt n ps p q = originAt n qs p q := by
  simp only [originAt,compatible_eq h,pages_eq h]
  congr 1
  have each (l : Entry) (foreign : l.kind ≠ 1) :
      (if l.kind == 1 && p.va+l.file.pos ≥ l.va && p.va+l.file.pos-l.va+p.file.len ≤ n &&
        filePagesWith qs q (fun flags => flags &&& 4 != 0) (p.va+l.file.pos-l.va) p.va p.file.len
        then some (p.va+l.file.pos-l.va) else none) = none := by simp [foreign]
  rw [← search_loads ps _ each,h,search_loads qs _ each]

theorem origins_eq (h : loads ps = loads qs) (n : Nat) (p : Entry) :
    noteOrigins n ps p = noteOrigins n qs p := by
  simp only [noteOrigins,compatible_eq h,origin_eq h]

theorem mapped_eq (h : loads ps = loads qs) (va len : Nat) (pages : List Nat) :
    NeededRead.mapped ps va len pages = NeededRead.mapped qs va len pages := by
  have owners := congrArg (fun (xs : Array Entry) =>
    xs.toList.filter (fun p => (Area.mk p.va p.extent).overlaps ⟨va,len⟩)) h
  simp only [loads,Array.toList_filter,List.filter_filter] at owners
  simp only [NeededRead.mapped,touching,pages_eq h]
  congr 2
  simpa only [Bool.and_comm] using owners

open private layers layer Layer from ElfTheory.LoadMapping

private theorem layers_loads (ps : Array Entry) (q : Nat) :
    layers q (loads ps) = layers q ps := by
  apply Array.toList_inj.mp
  simp only [layers,loads,Array.toList_filter,Array.toList_map]
  induction ps.toList with
  | nil => rfl
  | cons p rest ih =>
    by_cases h : p.kind = 1 <;> simp [List.filter_cons,layer,h,ih]

theorem agrees_left_eq {a b c : Array Entry} (h : loads a = loads b) :
    LoadMapping.agrees a c = LoadMapping.agrees b c := by
  have ls (q : Nat) : layers q a = layers q b := by rw [← layers_loads a q,h,layers_loads]
  simp only [LoadMapping.agrees,compatible_eq h,ls]

end LoadRoster
