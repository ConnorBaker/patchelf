import JointSpelling
open FixedSpelling
open private List.partitionMap.go from Init.Data.List.BasicAux
namespace JointSpelling

private theorem fold_cell (xs : Cells) (k : Nat) (v : UInt8) (m : Std.HashMap Nat UInt8)
    (unique : ∀ p ∈ xs, p.1 = k → p.2 = v) (has : m[k]? = some v ∨ (k,v) ∈ xs) :
    (xs.foldl (fun t p => t.insert p.1 p.2) m)[k]? = some v := by
  induction xs generalizing m with
  | nil => simpa using has
  | cons p xs ih => apply ih <;> grind

/-- Compatible demands remain compatible after discarding any occurrences. -/
private theorem subset_compatible {src : ByteArray} {xs ys : Cells} (sub : xs ⊆ ys)
    (all : Compatible src ys) : Compatible src xs := by
  intro p mem
  have req := all p (sub mem)
  refine ⟨req.1,?_⟩
  rw [demands,Std.HashMap.Equiv.getElem?_eq Std.HashMap.ofList_equiv_foldl]
  apply fold_cell _ _ _ _ _ (.inr mem)
  intro q h eq
  have other := (all q (sub h)).2
  rw [eq,req.2] at other
  exact (Option.some.inj other).symm

/-- A single compatible byte assignment supplies the seed and one whole alternative
for every field. The witness need not be the assignment elected by the search. -/
def Feasible (src : ByteArray) (groups : List (List Cells)) (seed : Cells) : Prop :=
  ∃ assignment, Compatible src assignment ∧ seed ⊆ assignment ∧
    ∀ offers ∈ groups, ∃ offer ∈ offers, offer ⊆ assignment

theorem select_complete {src groups seed} (h : Feasible src groups seed) :
    ∃ out, select src groups seed = some out := by
  obtain ⟨assignment,fit,seeded,offers⟩ := h
  induction groups generalizing seed with
  | nil => exact ⟨_,rfl⟩
  | cons xs rest ih =>
    obtain ⟨x,mem,sub⟩ := offers xs (by simp)
    have joined : x ++ seed ⊆ assignment := List.append_subset.mpr ⟨sub,seeded⟩
    obtain ⟨out,tail⟩ := ih joined (fun y hy => offers y (List.mem_cons_of_mem _ hy))
    apply Option.isSome_iff_exists.mp
    rw [select,List.isSome_findSome?,List.any_eq_true]
    exact ⟨x,mem,by simp [subset_compatible joined fit,tail]⟩

theorem select_iff {src groups seed} (initial : Compatible src seed) :
    (∃ out, select src groups seed = some out) ↔ Feasible src groups seed :=
  ⟨fun ⟨out,found⟩ => ⟨out,select_spec initial found⟩,select_complete⟩

private def classified (group : List Cells) : Cells ⊕ List Cells :=
  match group with | [only] => .inl only | more => .inr more

private abbrev Covers (groups : List (List Cells)) (out : Cells) :=
  ∀ group ∈ groups, ∃ offer ∈ group, offer ⊆ out

private theorem cons_covers {g gs s} :
    Covers (g::gs) s ↔ (∃ x ∈ g, x ⊆ s) ∧ Covers gs s := List.forall_mem_cons
private theorem append_covers {xs ys s} : Covers (xs++ys) s ↔ Covers xs s ∧ Covers ys s := List.forall_mem_append

private theorem partition_covers (groups : List (List Cells)) (out : Cells)
    (forced : Array Cells) (branches : Array (List Cells)) :
    let part := List.partitionMap.go classified groups forced branches
    (part.1.flatten ⊆ out ∧ Covers part.2 out) ↔
      forced.toList.flatten ⊆ out ∧ Covers branches.toList out ∧ Covers groups out := by
  induction groups generalizing forced branches with
  | nil => simp [List.partitionMap.go,Covers]
  | cons g gs ih =>
    match g with
    | [] => simp [List.partitionMap.go,classified,ih,cons_covers,Array.toList_push,append_covers]
    | [x] => simp [List.partitionMap.go,classified,ih,cons_covers,List.append_subset]; grind
    | x::y::xs => simp [List.partitionMap.go,classified,ih,cons_covers,append_covers]; grind

/-- Singleton fields can be fixed before the search without losing any simultaneous
solution. The alternative elected by the search satisfies *all* original groups. -/
theorem grouped_complete {src groups seed} (h : Feasible src groups seed) :
    let part := groups.partitionMap classified
    let fixed := part.1.flatten ++ seed
    Compatible src fixed ∧ ∃ out, select src part.2 fixed = some out ∧ Compatible src out ∧
      seed ⊆ out ∧ ∀ os ∈ groups, ∃ field ∈ os, field ⊆ out := by
  generalize split : groups.partitionMap classified = both
  obtain ⟨forced,branches⟩ := both
  have joined (out : Cells) : (forced.flatten ⊆ out ∧ Covers branches out) ↔ Covers groups out := by
    have part := partition_covers groups out #[] #[]
    unfold List.partitionMap at split
    simpa [split,Covers] using part
  obtain ⟨all,ok,seeded,fields⟩ := h
  obtain ⟨only,other⟩ := (joined all).mpr fields
  have fixed : forced.flatten ++ seed ⊆ all := List.append_subset.mpr ⟨only,seeded⟩
  have legal := subset_compatible fixed ok
  obtain ⟨out,chosen⟩ := select_complete (seed := forced.flatten ++ seed) ⟨all,ok,fixed,other⟩
  obtain ⟨accept,leading,found⟩ := select_spec legal chosen
  obtain ⟨head,tail⟩ := List.append_subset.mp leading
  exact ⟨legal,out,chosen,accept,tail,(joined out).mp ⟨head,found⟩⟩

/-- Field demands have the final say. A retired byte survives wherever its address
is absent from those demands. Other addresses retain their original byte. -/
theorem retire_then_install {src retire fields} (old : Compatible src retire) (work : Compatible src fields) :
    let out := install (install src retire) fields
    (∀ p ∈ fields, out.data[p.1]? = some p.2) ∧
    (∀ p ∈ retire, p.1 ∉ fields.map Prod.fst → out.data[p.1]? = some p.2) ∧
    (∀ i : Nat, i ∉ fields.map Prod.fst → i ∉ retire.map Prod.fst → out.data[i]? = src.data[i]?) := by
  have before := install_spec src retire old
  have after := install_spec (install src retire) fields (by simpa only [Compatible,before.1] using work)
  exact ⟨after.2.1,fun p h free => (after.2.2 _ free).trans (before.2.1 p h),
    fun i hf hr => (after.2.2 i hf).trans (before.2.2 i hr)⟩

end JointSpelling
