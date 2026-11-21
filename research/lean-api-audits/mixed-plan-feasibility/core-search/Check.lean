import Feasible
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
open Patchelf.Elf.MappedRequirements Patchelf.Elf.NeededReplacement
namespace Patchelf.Elf.NeededReplacement.Feasibility

private instance {sites text site i goals} : Decidable (PathIndex.Candidate sites text site i goals) := by
  unfold PathIndex.Candidate; infer_instance

/-- Source-only check of supplied pair ranks and provider indices. -/
def check (src text : ByteArray) (pairs : List Names) (s : Source)
    (left right : Nat) (codes : List Nat) : Option (PLift (∃ ws, mixedPathPlan src text pairs s = .ok ws)) := do
  match ha : mixedPathChoices src text pairs s with
  | .error _ => none
  | .ok p =>
    match hx : p.left[left]?, hy : p.right[right]? with
    | some x, some y => do
      let sites := p.projected src (x++y)
      let picked := sites.toList.zip codes
      if hlen : sites.toList.length = codes.length then
        if h : ∀ item ∈ picked, PathIndex.Candidate sites .empty item.1 item.2 p.m.goals ∧
            (item.1.old ≠ item.2 → p.m.allowed item.1 = true) then
          if lic : Licensed src (x++y) p.reads then
            if endLic : Licensed src (PathIndex.words p.m.format picked ++ (x++y)) p.reads then
              return ⟨sufficient ha (List.mem_of_getElem? hx) (List.mem_of_getElem? hy) lic
                ⟨⟨by simp [picked,List.map_fst_zip,hlen]; rfl,fun a i hi => h (a,i) hi⟩,endLic⟩⟩
      none
    | _, _ => none


end Patchelf.Elf.NeededReplacement.Feasibility
