import OriginalResources
open Patchelf Elf ClassView StoredNeeded MappedPathSet VersionSupport
namespace StoredPreflight
theorem keys (h : SameSelectors s t) : objectWorldKeys t = objectWorldKeys s := by
  have e := congrArg (List.map (fun k : Nat × List (ObjectKey × Bool) => (k.1,k.2.map Prod.fst))) h.mapped
  simpa [objectWorldKeys,roster,roleKey,List.map_map,Function.comp_def] using e

theorem oldAbsence (h : SameSelectors s t) (empty : EmptyRoles s) : EmptyRoles t := by
  intro w hw r hr
  have mw : (w.1,w.2.map roleKey) ∈ roster s := h.mapped ▸ List.mem_map_of_mem hw
  obtain ⟨z,hz,e⟩ := List.mem_map.mp mw
  have rk : z.2.map roleKey = w.2.map roleKey := congrArg Prod.snd e
  have mem : roleKey r ∈ z.2.map roleKey := rk ▸ List.mem_map_of_mem hr
  obtain ⟨q,hq,eq⟩ := List.mem_map.mp mem
  exact Bool.and_eq_true_iff.mp ((congrArg Prod.snd eq).symm.trans (Bool.and_eq_true_iff.mpr (empty z hz q hq)))


end StoredPreflight
