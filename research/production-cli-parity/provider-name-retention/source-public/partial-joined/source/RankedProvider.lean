import ProviderPlan
open Patchelf.Elf ClassView StoredNeeded MappedRequirements NeededReplacement
namespace ProviderSource
set_option linter.unusedSimpArgs false
private instance {sites text site i goals} : Decidable (PathIndex.Candidate sites text site i goals) := by
  unfold PathIndex.Candidate; infer_instance
private theorem skipNone (xs : List α) (g : α → Option β) (h : ∀ a ∈ xs, g a = none) :
    xs.findSome? g = none := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [List.findSome?_cons,h a (by simp),ih (fun x hx => h x (by simp [hx]))]
private theorem hit (xs : List α) (g : α → Option β) (i : Nat) (front : ∀ x ∈ xs.take i, g x = none)
    (atI : xs[i]? = some x) (ok : g x = some b) : xs.findSome? g = some b := by
  rw [←List.take_append_drop i xs,List.findSome?_append,skipNone _ _ front]
  obtain ⟨hi,hx⟩ := List.getElem?_eq_some_iff.mp atI
  rw [List.drop_eq_getElem_cons hi,hx,List.findSome?_cons,ok];rfl
def ranked (src : ByteArray) (path : Option ByteArray) (ps : List Names) (s : Source)
    (protect absent : Bool) (left right : Nat) (codes : List Nat) :
    Option {ws // providerPathPlan src path ps s protect absent = .ok ws} := do
  match acq : providerChoicesFor src path ps s protect absent with
  | .error _ => none
  | .ok p =>
    match lx : p.left[left]?, ry : p.right[right]? with
    | some x, some y => do
      let selected := fun a b => p.m.assignment? p.areas p.reads src (a++b)
      if fst : ∀ a ∈ p.left.take left, ∀ b ∈ p.right, selected a b = none then
        if snd : ∀ b ∈ p.right.take right, selected x b = none then
          let ws := x++y
          let sites := p.m.projected p.areas src ws
          let picked := sites.toList.zip codes
          if hlen : sites.toList.length = codes.length then
            if h : ∀ q ∈ picked, PathIndex.Candidate sites .empty q.1 q.2 p.m.goals ∧ (q.1.old ≠ q.2 → p.m.allowed q.1 = true) then
              if lic : Licensed src ws p.reads then
                if all : Licensed src (PathIndex.words p.m.format picked ++ ws) p.reads then
                  return ⟨PathIndex.words p.m.format picked ++ ws,by
                    have res : PathIndex.Resources p.m.format src .empty sites p.m.allowed picked ws p.reads p.m.goals :=
                      ⟨⟨by simp [picked,List.map_fst_zip,hlen],fun a i hi => h (a,i) hi⟩,all⟩
                    have choose : selected x y = some (PathIndex.words p.m.format picked ++ ws) := by
                      change p.m.assignment? p.areas p.reads src ws = _
                      unfold OccurrenceMaterials.assignment?
                      rw [if_pos lic,planPathIndices_useful res]
                    have inside := hit p.right (selected x) right snd ry choose
                    have selectedPair := hit p.left (fun a => p.right.findSome? (selected a)) left
                      (fun a ha => skipNone _ _ (fst a ha)) lx inside
                    dsimp only [selected] at selectedPair
                    simp [providerPathPlan,acq,selectedPair,bind,Except.bind,pure,Except.pure]⟩
      none
    | _,_ => none
end ProviderSource
