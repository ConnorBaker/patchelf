import EagerPlacedBudget
namespace ElfDenotation.EagerPlaced
open Growth Growth.FormatSpec ScalarDescriptionProbe TypedRelocations RuntimeRoles EagerVersym
open TypedGapInsertion UsefulConstruction GapInsertion SharedDocument LocalRoles NamedSectionTable RelocationNames
open RuntimeSymbolBindings

private theorem rows3 {α β : Type} (xs : List α) (a b c : α → Except String β)
    (each : ∀ x ∈ xs, ∃ v, a x = .ok v ∧ b x = .ok v ∧ c x = .ok v) :
    ∃ vals, xs.mapM a = .ok vals ∧ xs.mapM b = .ok vals ∧ xs.mapM c = .ok vals := by
  induction xs with
  | nil => exact ⟨[],rfl,rfl,rfl⟩
  | cons x rest ih =>
    obtain ⟨v,va,vb,vc⟩ := each x (by simp)
    obtain ⟨vs,as,bs,cs⟩ := ih (fun y member => each y (by simp [member]))
    exact ⟨v::vs,by simp [List.mapM_cons,va,as,Bind.bind,Except.bind,Pure.pure,Except.pure],
      by simp [List.mapM_cons,vb,bs,Bind.bind,Except.bind,Pure.pure,Except.pure],
      by simp [List.mapM_cons,vc,cs,Bind.bind,Except.bind,Pure.pure,Except.pure]⟩

theorem query_reads
    (c : PlacementConditions true src before .runpath text rx rw relro dyn ri wi li di sym got ss ps)
    (shape : scheduleWithReuse true src before .runpath text = .ok w)
    (q : Except String Queries) (good : permitted c q = true)
    (fr : SymbolRunpathChoice.Framed (w.emit src) dst writes)
    (budget : ∀ z ∈ writes, (versionLocations c).1.offset ≤ z.1 ∧
      z.1+z.2 ≤ (versionLocations c).1.offset+(requestedDynamicSize before .runpath text-16))
    (fresh final : Input) (om : fresh.order = before.image.order) (ofn : final.order = before.image.order)
    (pm : fresh.programs = ContextReads.sourcePrograms c) (pf : final.programs = ContextReads.sourcePrograms c) :
    ∃ val, runQueries src (ofBoundary before) q = .ok val ∧ runQueries (w.emit src) fresh q = .ok val ∧
      runQueries dst final q = .ok val := by
  cases q with
  | error e => cases good
  | ok q =>
    cases q with
    | none => exact ⟨none,rfl,rfl,rfl⟩
    | some triple =>
      obtain ⟨base,main,plt⟩ := triple
      have each (r) (member : r ∈ main++plt) := cell_reads c shape (List.all_eq_true.mp good r member) fr budget
      obtain ⟨m,mo,mm,mf⟩ := rows3 main _ _ _ (fun r member => each r (List.mem_append_left _ member))
      obtain ⟨p,po,pm',pf'⟩ := rows3 plt _ _ _ (fun r member => each r (List.mem_append_right _ member))
      refine ⟨some (m,p),?_,?_,?_⟩
      · simp [runQueries,ofBoundary,mo,po,Bind.bind,Except.bind,Pure.pure,Except.pure]
      · simp [runQueries,om,pm,mm,pm',Bind.bind,Except.bind,Pure.pure,Except.pure]
      · simp [runQueries,ofn,pf,mf,pf',Bind.bind,Except.bind,Pure.pure,Except.pure]
end ElfDenotation.EagerPlaced
