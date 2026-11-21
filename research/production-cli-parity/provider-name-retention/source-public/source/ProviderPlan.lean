import Patchelf.Elf.MixedPathSpelling
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
open Patchelf.Elf.MappedRequirements Patchelf.Elf.NeededReplacement
namespace Patchelf.Elf.NeededReplacement.Feasibility

private instance {sites text site i goals} : Decidable (PathIndex.Candidate sites text site i goals) := by
  unfold PathIndex.Candidate; infer_instance

private theorem providerFirst (acq : providerChoicesFor src path pairs s protect = .ok p)
    (lx : p.left = x::xs) (ry : p.right = y::ys) (lic : Licensed src (x++y) p.reads)
    (res : PathIndex.Resources p.m.format src .empty (p.m.projected p.areas src (x++y))
      p.m.allowed picked (x++y) p.reads p.m.goals) :
    providerPathPlan src path pairs s protect = .ok (PathIndex.words p.m.format picked ++ (x++y)) := by
  unfold providerPathPlan; rw [acq]
  simp [Bind.bind,Except.bind,lx,ry,List.findSome?_cons,OccurrenceMaterials.assignment?,lic,planPathIndices_useful res,pure,Except.pure]

/-- Source-only check of supplied pair ranks and provider indices. -/
def providerExact (src : ByteArray) (path : Option ByteArray) (pairs : List Names) (s : Source)
    (protect : Bool) (codes : List Nat) : Option {ws // providerPathPlan src path pairs s protect = .ok ws} := do
  match ha : providerChoicesFor src path pairs s protect with
  | .error _ => none
  | .ok p =>
    match hx : p.left, hy : p.right with
    | x::_, y::_ => do
      let sites := p.m.projected p.areas src (x++y)
      let picked := sites.toList.zip codes
      if hlen : sites.toList.length = codes.length then
        if h : ∀ item ∈ picked, PathIndex.Candidate sites .empty item.1 item.2 p.m.goals ∧
            (item.1.old ≠ item.2 → p.m.allowed item.1 = true) then
          if lic : Licensed src (x++y) p.reads then
            if endLic : Licensed src (PathIndex.words p.m.format picked ++ (x++y)) p.reads then
              return ⟨_,providerFirst ha hx hy lic
                ⟨⟨by simp [picked,List.map_fst_zip,hlen]; rfl,fun a i hi => h (a,i) hi⟩,endLic⟩⟩
      none
    | _, _ => none


end Patchelf.Elf.NeededReplacement.Feasibility
