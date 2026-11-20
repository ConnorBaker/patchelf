import RemovalObservationPlan
import QueryObservationTransport
namespace ElfDenotation.RelocationNames
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore RuntimeSymbolBindings
open SymbolObservation TypedRelocations RuntimeTrailingRemoval RuntimePoolText NameOnly.RuntimeCore
set_option linter.concreteInstances false
variable [QueryPolicy]

/-- A budget is an independently selected virtual read, charged against planned file writes. -/
def mappedApart (programs : List NameOnly.RuntimeCore.Program) (address size lo len : Nat) : Bool :=
  match mapped (segments programs) address size with
  | .ok offset => decide (Apart offset size lo len)
  | .error _ => false

omit [QueryPolicy] in
theorem mapped_apart (e : Extent src programs) (ok : mappedApart programs e.address e.size lo len = true) :
    Apart e.offset e.size lo len := by simpa [mappedApart,e.mapping] using ok

abbrev RoleValue := Option (Nat × Nat × List (Row .rela))

def groupBudget (programs : List NameOnly.RuntimeCore.Program) (base lo len : Nat)
    (g : RoleValue) : Bool :=
  g.all fun (a,width,rows) => (width == 0 || mappedApart programs a width lo len) &&
    (ordinals rows).all (fun n => mappedApart programs (base+n*24) 24 lo len)

omit [QueryPolicy] in
theorem sub_apart {w : Nat × Nat} (old : Apart off size lo len) (beginning : lo ≤ w.1) (ending : w.1+w.2 ≤ lo+len) :
    Apart off size w.1 w.2 := by
  rcases old with h|h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

omit [QueryPolicy] in
theorem demand_apart (hit : readDemand src input sym n = .ok d)
    (word : mappedApart input.programs (sym.address+n*24) 24 lo len = true)
    (pool : Apart sym.offset sym.size lo len) :
    Apart d.offset 24 lo len ∧ Apart (sym.offset+d.cell.nameIndex.toNat) (d.cell.text.val.length+1) lo len := by
  unfold readDemand at hit
  cases hm : mapExtent src input.programs (sym.address+n*24) 24 with
  | error err => simp [hm,Bind.bind,Except.bind] at hit
  | ok e =>
    have ⟨a,size⟩ := mapExtent_fields hm
    cases hs : readCell src input.order sym.offset sym.size e.offset with
    | error err => simp [hm,hs,Bind.bind,Except.bind] at hit
    | ok cell =>
      simp only [hm,hs,Bind.bind,Except.bind,Pure.pure,Except.pure] at hit
      cases hit
      have loc := mapped_apart e (by simpa only [a,size] using word)
      obtain ⟨_,text⟩ := readCell_observed hs
      obtain ⟨_,_,inside,_,cap⟩ := cstringAt_success src sym.offset sym.size cell.nameIndex.toNat cell.text.val text
      refine ⟨by simpa only [size] using loc,?_⟩
      rcases pool with h|h
      · exact Or.inl (by dsimp; omega)
      · exact Or.inr (by dsimp; omega)

omit [QueryPolicy] in
private theorem origin_of_member {R : α → β → Prop} (rel : List.Forall₂ R xs ys)
    (mem : y ∈ ys) : ∃ x ∈ xs, R x y := by
  induction rel with
  | nil => simp at mem
  | cons h _ ih =>
    rcases List.mem_cons.mp mem with rfl|tail
    · exact ⟨_,List.mem_cons_self,h⟩
    · obtain ⟨x,hx,hy⟩ := ih tail
      exact ⟨_,List.mem_cons_of_mem _ hx,hy⟩

theorem group_demands (hit : readDemands src input sym rows = .ok ds)
    (budget : ∀ n ∈ ordinals rows, mappedApart input.programs (sym.address+n*24) 24 lo len = true)
    (pool : Apart sym.offset sym.size lo len) : ∀ d ∈ ds,
    Apart d.offset 24 lo len ∧ Apart (sym.offset+d.cell.nameIndex.toNat) (d.cell.text.val.length+1) lo len := by
  unfold readDemands at hit
  cases supported : rows.all QueryPolicy.supported with
  | false => simp [supported,require,Bind.bind,Except.bind] at hit
  | true =>
    simp only [supported,require,↓reduceIte,pure_bind] at hit
    have related := List.mapM_eq_ok_iff_forall₂.mp hit
    intro d hd
    obtain ⟨row,mem,read⟩ := origin_of_member related hd
    exact demand_apart read (budget _ (List.mem_map_of_mem mem)) pool

end ElfDenotation.RelocationNames
