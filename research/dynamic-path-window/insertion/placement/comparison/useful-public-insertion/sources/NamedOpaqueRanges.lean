import SourceSpanMapping
import SharedObserverRequirements
import PathDynamicLaws
namespace ElfDenotation.TypedGapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore UsefulConstruction GapInsertion

/-- Source relocation ranges keep a unique file backing at their old coordinates. -/
def opaqueMappings (before : DirectBoundary.Boundary source) (rw rx : Program)
    (wi ri backing poolSize : Nat) : Prop :=
  ∀ r ∈ before.image.retained, sourceOffsets before.image.programs rw rx wi ri backing poolSize
    r.address r.size = [r.offset]

private abbrev pairs : List (Nat × Nat) := [(7,8),(17,18),(36,35),(23,2)]
private def rangeStep (file : Buffer) (programs : List Program) (rows : List NameOnly.RuntimeCore.Dynamic) (pair : Nat × Nat) :
    Except String (Option (Extent file programs)) := do
  match ← selector rows pair.1, ← selector rows pair.2 with
  | none,none => return none
  | some addr,some size => return some (← mapExtent file programs addr size)
  | _,_ => throw "partial runtime relocation range outside name-only profile"

theorem emitted_opaque_ranges (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (facts : PreparedPathMeaning before desired edited)
    (comp : RenderedDynamic edited.pool edited.dynamicPlans (pathReferenceValue allocation before))
    (shape : List.Forall₂ (GapLoadGeometry.LoadShape rw rx wi ri (sourceBacking true source before mode path rw relro wi li)
      (requestedPoolSize before mode path)) before.image.programs.zipIdx programs)
    (same : target.size = source.size)
    (resources : opaqueMappings before rw rx wi ri (sourceBacking true source before mode path rw relro wi li)
      (requestedPoolSize before mode path)) :
    ∃ fresh, opaqueRanges target programs (comp.entries.map Entry.row) = .ok fresh := by
  obtain ⟨extents,observed,retained⟩ := decode_opaque before.imageRead
  change (do let xs ← pairs.mapM (rangeStep source before.image.programs before.image.dynamic.rows)
             pure (xs.filterMap id)) = .ok extents at observed
  cases traversed : pairs.mapM (rangeStep source before.image.programs before.image.dynamic.rows) with
  | error e => simp [traversed,Bind.bind,Except.bind] at observed
  | ok parts =>
    have extEq : parts.filterMap id = extents := by simpa only [traversed,Bind.bind,Except.bind,Pure.pure,Except.pure,Except.ok.injEq] using observed
    have rel := List.mapM_eq_ok_iff_forall₂.mp traversed
    suffices ∃ xs, pairs.mapM (rangeStep target programs (comp.entries.map Entry.row)) = .ok xs by
      obtain ⟨xs,ok⟩ := this
      exact ⟨xs.filterMap id,by change (do let ys ← pairs.mapM (rangeStep target programs (comp.entries.map Entry.row)); pure (ys.filterMap id)) = _; rw [ok]; rfl⟩
    apply List.exists_mapM_eq_ok_iff.mpr
    intro pair member
    have tags : (pair.1 ≠ 15 ∧ pair.1 ≠ 29) ∧ (pair.1 ≠ 5 ∧ pair.1 ≠ 10) ∧
      (pair.2 ≠ 15 ∧ pair.2 ≠ 29) ∧ (pair.2 ≠ 5 ∧ pair.2 ≠ 10) := by
      simp only [pairs,List.mem_cons,List.mem_nil_iff,or_false] at member
      rcases member with rfl|rfl|rfl|rfl <;> decide
    obtain ⟨i,hi,hpair⟩ := List.mem_iff_getElem.mp member
    have hj : i < parts.length := rel.length_eq ▸ hi
    have old := rel.get hi hj
    simp only [List.get_eq_getElem,hpair,rangeStep] at old
    simp only [rangeStep,PathDynamicLaws.rendered_retained_selector facts comp _ tags.1 tags.2.1,
      PathDynamicLaws.rendered_retained_selector facts comp _ tags.2.2.1 tags.2.2.2]
    cases a : selector before.image.dynamic.rows pair.1 with
    | error e => simp [a,Bind.bind,Except.bind] at old
    | ok oa =>
      cases b : selector before.image.dynamic.rows pair.2 with
      | error e => simp [a,b,Bind.bind,Except.bind] at old
      | ok ob =>
        cases oa <;> cases ob <;> simp only [a,b,Bind.bind,Except.bind,Pure.pure,Except.pure] at old ⊢
        · exact ⟨none,rfl⟩
        · cases old
        · cases old
        · rename_i addr width
          cases mapped : mapExtent source before.image.programs addr width with
          | error e => simp [mapped] at old
          | ok original =>
            have oldEq : some original = parts[i] := Except.ok.inj (by simpa only [mapped] using old)
            have m : original ∈ extents := by
              rw [← extEq]
              exact List.mem_filterMap.mpr ⟨_,List.getElem_mem hj,oldEq.symm⟩
            have src := resources _ (retained ▸ List.mem_map_of_mem m)
            obtain ⟨fresh,ready,_⟩ := map_source_span c shape same src original.noWrap original.fits
            have coords := mapExtent_fields mapped
            rw [← coords.1,← coords.2,ready]
            exact ⟨some fresh,rfl⟩
end ElfDenotation.TypedGapInsertion
