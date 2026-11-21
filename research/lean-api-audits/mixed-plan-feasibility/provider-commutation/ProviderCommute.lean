import Patchelf.Elf.PathRoleRequest
import Patchelf.Elf.StoredNeeded
namespace Patchelf.Elf.ClassView.ProviderCommute
open StoredNeeded
abbrev providerRows (ps : List Names) (rows : StringRefs) :=
  rows.map fun (tag,name) => (tag, if tag == 1 then rename ps name else name)

theorem parts (ps : List Names) (r : StringRefs) :
    (observePathRole (providerRows ps r)).retained = providerRows ps (observePathRole r).retained ∧
    (observePathRole (providerRows ps r)).paths = (observePathRole r).paths := by
  constructor
  · simp only [observe_eq,providerRows,Array.filter_map]; rfl
  · simp only [observe_eq,providerRows,Array.filter_map]
    change providerRows ps (r.filter fun x => pathTag x.1) = _
    apply Eq.trans (b := (r.filter fun x => pathTag x.1).map id) _ (Array.map_id ..)
    apply Array.map_congr_left
    intro ⟨k,n⟩ h
    have hk := (Array.mem_filter.mp h).2
    by_cases one : k = 1 <;> simp_all [pathTag]

theorem commute (ps : List Names) (r : StringRefs) (req) :
    (observePathRole (providerRows ps r)).request req [] = (observePathRole r).request req ps := by
  obtain ⟨a,b⟩ := parts ps r
  cases req <;> simp only [PathRoleValue.request,PathRoleValue.setPath,List.isEmpty_nil,if_true,a,b]
  all_goals cases ps <;> simp [providerRows,rename]

theorem afterRequest (ps : List Names) (old mid : StringRefs) (req)
    (h : observePathRole mid = (observePathRole old).request req []) :
    observePathRole (providerRows ps mid) = (observePathRole old).request req ps := by
  obtain ⟨a,b⟩ := parts ps mid
  rw [h] at a b
  cases e : observePathRole (providerRows ps mid) with
  | mk x y =>
    rw [e] at a b
    cases req <;> cases ps <;>
      simp_all only [PathRoleValue.request,PathRoleValue.setPath,List.isEmpty_nil,List.isEmpty_cons,
        if_true,providerRows,rename] <;> simp_all

theorem grouped (ps : List Names) (old mid fresh : List StringRefs) (req)
    (path : checkPathRoleRequest old mid req [] = .ok ())
    (providers : fresh = mid.map (providerRows ps)) :
    checkPathRoleRequest old fresh req ps = .ok () := by
  apply (checker_iff _ _ _ _).mpr
  have law := (checker_iff _ _ _ _).mp path
  subst fresh
  induction old generalizing mid with
  | nil => cases mid <;> simp_all
  | cons row tail ih =>
    cases mid with
    | nil => simp at law
    | cons m rest =>
      simp only [List.map_cons,List.cons.injEq,Function.comp_apply] at law ⊢
      exact ⟨afterRequest ps row m req law.1,ih rest ((checker_iff _ _ _ _).mpr law.2) law.2⟩

end Patchelf.Elf.ClassView.ProviderCommute
