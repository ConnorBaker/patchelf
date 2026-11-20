import RehomeAnchorBudget
import PlacedRemovalBudget
namespace ElfDenotation.RelocationNames
open Growth LocalRoles RoleCore SharedDocument DirectBoundary GapInsertion TypedGapInsertion
open TypedRelocations NameOnly.RuntimeCore
open private uniqueProgram in RehomeChoice.qualify
set_option linter.concreteInstances false
variable [QueryPolicy]

def RehomeAndRemove (src : Buffer) (text : Text) : Prop :=
  ∃ evidence, qualifyRehome true src text = .ok evidence ∧
    ∃ result, TypedGapInsertion.realize src (some (.runpath,text)) = .ok result ∧
      ∃ ready, qualifyRemove result.val = .ok ready

/-- One source traversal elects placement, legacy resources and future relocation read budgets. -/
def qualifySequence (src : Buffer) (text : Text) : Except String (PLift (RehomeAndRemove src text)) := do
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
                (required_selected address.property) (by
                  intro rs mem
                  obtain ⟨_,batches⟩ := Bool.and_eq_true_iff.mp query
                  have ready (rows) (inList : rows ∈ [optionRows v.val.1,optionRows v.val.2]) (n) (hn : n ∈ ordinals rows) :=
                    demand_of_ok c (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp batches rows inList)).2 n hn)
                  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
                  rcases mem with rfl|rfl
                  · exact budget_from_source c (range_of_admits c (Bool.and_eq_true_iff.mp ranges).1)
                      (ready _ List.mem_cons_self)
                  · exact budget_from_source c (range_of_admits c (Bool.and_eq_true_iff.mp ranges).2)
                      (ready _ (by simp))) core⟩⟩
          else throw "unsupported relocation or consulted ordinal unavailable"
        else throw "DT_SYMENT must uniquely select 24"
      else throw "relocation range unavailable"
    else throw "current-file removal geometry or symbol clearance"
  else throw "source placement"
end ElfDenotation.RelocationNames
