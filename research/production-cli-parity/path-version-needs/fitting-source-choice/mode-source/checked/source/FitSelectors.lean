import FitRows
open Patchelf.Elf.ClassView
namespace VersionSupport.Fitting

theorem filter_nonPath (rows : Array (Nat × Nat)) (p : (Nat × Nat) → Bool)
    (nonpath : ∀ r, p r = true → pathTag r.1 = false) :
    (nonPathRows rows).filter p = rows.filter p := by
  unfold nonPathRows
  rw [Array.filter_filter]
  congr 1
  funext r
  cases hp : p r <;> simp [*]

private theorem coordinate (rows : Array (Nat × Nat)) (tag : Nat) (diagnostic missing : String) :
    dynamicValue rows tag diagnostic missing =
      match (rows.filter (·.1 == tag)).toList with
      | [(_,value)] => .ok value
      | _ => .error s!"expected one {diagnostic}" := by
  let p := fun (r : Nat × Nat) => r.1 == tag
  let hits := rows.zipIdx.toList.filter (p ∘ Prod.fst)
  have values : (rows.filter p).toList = hits.map Prod.fst := by
    simp only [hits,← List.filter_map,← Array.toList_map, Array.zipIdx_map_fst,Array.toList_filter]
  have indices : rows.zipIdx.filterMap (fun (item,i) => if p item then some i else none) =
      (hits.map Prod.snd).toArray := by
    apply Array.toList_inj.mp
    simp only [hits,Array.toList_filterMap,← List.filterMap_eq_filter,List.map_filterMap]
    congr 1
    funext r
    cases h : p r.1 <;> simp [Option.guard,h]
  change dynamicValue rows tag diagnostic missing = match (rows.filter p).toList with
    | [(_,v)] => .ok v | _ => .error _
  rw [values]
  unfold dynamicValue uniqueIndex
  rw [indices]
  cases h : hits with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil =>
      have mem : a ∈ rows.zipIdx.toList := (List.mem_filter.mp (show a ∈ hits by simp [h])).1
      have atRow : rows[a.2]? = some a.1 := by
        rw [← Array.getElem?_toList]
        exact List.mem_zipIdx_iff_getElem?.mp (by simpa only [Array.toList_zipIdx] using mem)
      rcases a with ⟨⟨tagA,val⟩,idx⟩
      dsimp only [List.map_cons,List.map_nil] at *
      delta uniqueIndex.match_3
      simp only [dif_pos (show #[idx].size = 1 from rfl)]
      simp only [pure_bind,Array.getLit,show #[idx][0] = idx from rfl,atRow]
      rfl
    | cons b rest => rfl

theorem dynamic_nonPath (rows : Array (Nat × Nat)) (tag : Nat) (diagnostic missing : String)
    (h : pathTag tag = false) :
    dynamicValue (nonPathRows rows) tag diagnostic missing = dynamicValue rows tag diagnostic missing := by
  rw [coordinate,coordinate,filter_nonPath _ _ (by intro r hr; simpa [(beq_iff_eq.mp hr)] using h)]

end VersionSupport.Fitting
#print axioms VersionSupport.Fitting.dynamic_nonPath
