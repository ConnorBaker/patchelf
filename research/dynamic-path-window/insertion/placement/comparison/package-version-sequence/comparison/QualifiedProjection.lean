import RehomeSequence
namespace ElfDenotation.RelocationNames
open Growth LocalRoles RoleCore SharedDocument DirectBoundary GapInsertion TypedGapInsertion
open TypedRelocations NameOnly.RuntimeCore
open private uniqueProgram in RehomeChoice.qualify
set_option linter.concreteInstances false
section generic
variable [QueryPolicy]

/-- One source traversal elects placement, legacy resources and future relocation read budgets. -/
private def historicalQualify (src : Buffer) (text : Text) : Except String (PLift (RehomeAndRemove src text)) := do
  let ⟨b,br⟩ ← MonadAttach.attach (readBoundary src)
  let programs := b.image.programs
  let ⟨(rx,ri),hr⟩ ← MonadAttach.attach (uniqueProgram programs (fun p => p.kind.val == 1 && p.flags.val == 5) "RX selection")
  let ⟨(rw,wi),hw⟩ ← MonadAttach.attach (uniqueProgram programs (fun p => p.kind.val == 1 && p.flags.val == 6) "RW selection")
  let ⟨(relro,li),hl⟩ ← MonadAttach.attach (uniqueProgram programs (fun p => p.kind.val == 0x6474e552) "RELRO selection")
  let ⟨(dyn,di),hd⟩ ← MonadAttach.attach (uniqueProgram programs (fun p => p.kind.val == 2) "DYNAMIC selection")
  let ⟨(sym,got,ss),hs⟩ ← MonadAttach.attach (PathWindowEdit.qualifiedSites src b)
  let ⟨ps,hp⟩ ← MonadAttach.attach (PathWindowEdit.poolSectionSite src b)
  if h : sourcePlacement? true src b .runpath text rx rw relro dyn ri wi li di sym got ss ps = true then
    let ⟨u,hu⟩ ← MonadAttach.attach (qualifyUseful h)
    let c := sourcePlacement_iff.mp h
    if extra : RehomeRemoval.Geometry c ∧ RehomeReferences.SymbolClear b (versionLocations c).1 (versionLocations c).2 (requestedDynamicSize b .runpath text-16) = true then
      let v ← MonadAttach.attach (RuntimeRoles.discover src b.image.order programs b.image.dynamic.rows)
      if ranges : admitsRole c v.val.1 && admitsRole c v.val.2 then
        let rs := b.image.dynamic.rows
        let address ← MonadAttach.attach (RoleCore.required rs 6)
        if entry : selector rs 11 = .ok (some 24) then
          let batches := [optionRows v.val.1,optionRows v.val.2]
          if query : supported rs && batches.all (fun rows =>
              rows.all QueryPolicy.supported && (ordinals rows).all (demandOK c address.val)) then
            let budget := groupBudget (ContextReads.sourcePrograms c) address.val
              (versionLocations c).1.offset (requestedDynamicSize b .runpath text-16)
            if groups : [roleGeometry v.val.1,roleGeometry v.val.2].all budget then
              return ⟨by
                change readBoundary src = .ok b at br
                change uniqueProgram programs _ _ = .ok (rx,ri) at hr
                change uniqueProgram programs _ _ = .ok (rw,wi) at hw
                change uniqueProgram programs _ _ = .ok (relro,li) at hl
                change uniqueProgram programs _ _ = .ok (dyn,di) at hd
                change PathWindowEdit.qualifiedSites src b = .ok (sym,got,ss) at hs
                change PathWindowEdit.poolSectionSite src b = .ok ps at hp
                change qualifyUseful h = .ok u at hu
                dsimp only [programs] at hr hw hl hd
                have hv := v.property
                dsimp only [programs] at hv
                have ha := address.property
                dsimp only [rs] at ha entry
                dsimp only [rs,batches,c] at ranges query
                have core : ∃ evidence, qualifyRehome true src text = .ok evidence := by
                  refine ⟨⟨?_⟩,?_⟩
                  · obtain ⟨yes,shapes⟩ := Bool.and_eq_true_iff.mp query
                    obtain ⟨r,run,geo,observed⟩ := public_queries h u.2.down v.property
                      (range_of_admits c (Bool.and_eq_true_iff.mp ranges).1)
                      (range_of_admits c (Bool.and_eq_true_iff.mp ranges).2) yes entry
                      (required_selected address.property) (by
                        intro rows mem
                        obtain ⟨types,ds⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp shapes rows mem)
                        exact ⟨types,fun n hn => demand_of_ok c (List.all_eq_true.mp ds n hn)⟩)
                    exact ⟨_,run,geo,fun _ => observed⟩
                  · simp only [qualifyRehome,br,hr,hw,hl,hd,hs,hp,h,hu,Bind.bind,Except.bind,
                    SharedLoadGeometry.attach_ok _ hv,ranges,↓reduceDIte,
                    SharedLoadGeometry.attach_ok _ ha,entry,query,Pure.pure,Except.pure]
                obtain ⟨evidence,core⟩ := core
                exact ⟨evidence,core,rehome_remove_admission h u.2.down extra.1 extra.2 v.property entry
                  (required_selected address.property) (List.all_eq_true.mp groups) core⟩⟩
            else throw "consulted table or symbol span overlaps future DYNAMIC removal"
          else throw "unsupported relocation or consulted ordinal unavailable"
        else throw "DT_SYMENT must uniquely select 24"
      else throw "relocation range unavailable"
    else throw "current-file removal geometry or symbol clearance"
  else throw "source placement"
omit [QueryPolicy] in
private theorem except_map_bind (f : β → γ) (a : Except String α) (g : α → Except String β) :
    (a >>= g).map f = a >>= (fun x => (g x).map f) := by cases a <;> rfl

omit [QueryPolicy] in
private theorem except_map_branch (f : β → γ) (p : Prop) [Decidable p]
    (left : p → Except String β) (right : ¬p → Except String β) :
    (dite p left right).map f = dite p (fun h => (left h).map f) (fun h => (right h).map f) := by
  split <;> rfl

omit [QueryPolicy] in
private theorem except_map_pure (f : β → γ) (x : β) :
    (pure x : Except String β).map f = pure (f x) := rfl

omit [QueryPolicy] in
private theorem except_map_throw (f : β → γ) (e : String) :
    (throw e : Except String β).map f = throw e := rfl

theorem qualifier_projection_exact (src : Buffer) (text : Text) :
    qualifySequence src text = historicalQualify src text := by
  unfold qualifySequence prepareSequence historicalQualify
  simp only [except_map_bind,except_map_branch,except_map_pure,except_map_throw]

end generic
section
local instance : QueryPolicy := aarch64Names
private def historicalSequence (src : Buffer) (text : Text) : Except String (Sequence src text) := do
  let h ← historicalQualify src text
  let r ← MonadAttach.attach (TypedGapInsertion.realize src (some (.runpath,text)))
  let d ← MonadAttach.attach (RolePlacementOperations.remove r.val.val)
  return ⟨r.val.val,d.val.val.target,⟨r.val,r.property,rfl⟩,⟨d.val,d.property,rfl⟩,by
    obtain ⟨_,s,ok,eff,_⟩ := sequence_effect h.down
    cases Except.ok.inj (ok.symm.trans r.property)
    exact eff,by
    obtain ⟨_,s,ok,eff,_⟩ := sequence_effect h.down
    cases Except.ok.inj (ok.symm.trans r.property)
    exact RehomeRemoval.restoration eff d.val.val.effect,by
    obtain ⟨_,s,ok,_,obs,_⟩ := sequence_effect h.down
    cases Except.ok.inj (ok.symm.trans r.property)
    exact obs,by
    obtain ⟨_,s,ok,_,⟨g,x,a,b⟩,_⟩ := sequence_effect h.down
    cases Except.ok.inj (ok.symm.trans r.property)
    obtain ⟨k,y,u,v⟩ := d.val.property
    cases Except.ok.inj (b.symm.trans u)
    exact ⟨k.trans g,_,a,v⟩⟩

theorem sequence_exact (src : Buffer) (text : Text) :
    runSequence src text = historicalSequence src text := by
  unfold runSequence historicalSequence
  rw [qualifier_projection_exact]
  rfl
end
end ElfDenotation.RelocationNames
