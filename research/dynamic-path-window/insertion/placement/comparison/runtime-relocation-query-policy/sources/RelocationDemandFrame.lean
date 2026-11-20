import RelocationPlan
namespace ElfDenotation.RelocationNames
-- The observation policy is intentionally an implicit module-wide parameter.
set_option linter.concreteInstances false
variable [QueryPolicy]
open Growth LocalRoles RoleCore RuntimeSymbolBindings SymbolObservation NameOnly.RuntimeCore

omit [QueryPolicy] in
theorem readDemand_frame (input : Input) (sym : Symbols) (d : Demand)
    (old : readDemand src input sym ordinal = .ok d)
    (poolFits : sym.offset+sym.size ≤ src.size)
    (clear : demandsClear sym [d] writes = true)
    (frame : SymbolRunpathChoice.Framed src dst writes)
    (idx : Fin (256^8)) : readDemand dst (append input idx) sym ordinal = .ok d := by
  unfold readDemand at old ⊢
  cases hm : mapExtent src input.programs (sym.address+ordinal*24) 24 with
  | error err => simp [hm,Bind.bind,Except.bind] at old
  | ok e =>
    have fields := mapExtent_fields hm
    obtain ⟨fresh,mapped,offset⟩ := map_same (dst:=dst) e frame.1
    rw [fields.1,fields.2] at mapped
    cases hc : readCell src input.order sym.offset sym.size e.offset with
    | error err => simp [hm,hc,Bind.bind,Except.bind] at old
    | ok cell =>
      simp only [hm,hc,Bind.bind,Except.bind,Pure.pure,Except.pure] at old
      cases old
      have read := demand_cell_frame input sym ⟨ordinal,e.offset,cell⟩ hc poolFits clear frame
      simp only [append,mapped,offset,Bind.bind,Except.bind,read,Pure.pure,Except.pure]

omit [QueryPolicy] in
theorem demandsClear_member (checked : demandsClear sym ds writes = true) (member : d ∈ ds) :
    demandsClear sym [d] writes = true := by
  apply List.all_eq_true.mpr
  intro w hw
  apply List.all_eq_true.mpr
  intro x hx
  have eq : x=d := by simpa using hx
  subst x
  exact List.all_eq_true.mp (List.all_eq_true.mp checked w hw) d member

theorem readDemands_frame (input : Input) (sym : Symbols)
    (old : readDemands src input sym rows = .ok ds)
    (poolFits : sym.offset+sym.size ≤ src.size)
    (clear : demandsClear sym ds writes = true)
    (frame : SymbolRunpathChoice.Framed src dst writes) (idx : Fin (256^8)) :
    readDemands dst (append input idx) sym rows = .ok ds := by
  unfold readDemands at old ⊢
  cases guard : (require (rows.all QueryPolicy.supported)
      "unsupported AArch64 relocation type in symbol-query profile" : Except String Unit) with
  | error err => simp [guard,Bind.bind,Except.bind] at old
  | ok u =>
    simp only [guard,Bind.bind,Except.bind] at old ⊢
    generalize rows.filter QueryPolicy.queries = selected at old ⊢
    apply List.mapM_eq_ok_iff_forall₂.mpr
    have related : List.Forall₂ (fun (row : TypedRelocations.Row .rela) (d : Demand) =>
        readDemand src input sym row.rawSymbol.toNat = .ok d) selected ds :=
      List.mapM_eq_ok_iff_forall₂.mp old
    revert clear
    induction related with
    | nil => intro _;exact .nil
    | @cons row d rows ds read rest ih =>
      intro clear
      apply List.Forall₂.cons
      · exact readDemand_frame input sym d read poolFits
          (demandsClear_member clear (by simp)) frame idx
      · apply ih (List.mapM_eq_ok_iff_forall₂.mpr rest)
        apply List.all_eq_true.mpr
        intro w hw
        apply List.all_eq_true.mpr
        intro x hx
        exact List.all_eq_true.mp (List.all_eq_true.mp clear w hw) x (by simp [hx])
end ElfDenotation.RelocationNames
