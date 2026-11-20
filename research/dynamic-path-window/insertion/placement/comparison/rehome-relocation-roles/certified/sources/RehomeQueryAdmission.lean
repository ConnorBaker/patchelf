import PlacedPublicQueries
import RehomeChoice
namespace ElfDenotation.RelocationNames
open Growth LocalRoles RoleCore DirectBoundary GapInsertion TypedGapInsertion TypedRelocations NameOnly.RuntimeCore
open private uniqueProgram in RehomeChoice.qualify
def admitsRole
    (c : PlacementConditions true src before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (r : Option (RuntimeRoles.Range src before.image.order before.image.programs role)) : Bool :=
  r.all fun found => decide (mapped (RuntimeRoles.segments (ContextReads.sourcePrograms c)) found.extent.address
    found.extent.size = .ok found.extent.offset) && rehomeSpan c found.extent.offset found.extent.size

theorem range_of_admits
    (c : PlacementConditions true src before mode path rx rw relro dyn ri wi li di sym got ss ps)
    {observed : Option (RuntimeRoles.Range src before.image.order before.image.programs role)}
    (ok : admitsRole c observed = true) (r) (same : observed = some r) : rangeReady c r := by
  subst observed
  simpa [admitsRole,rangeReady] using ok

def demandOK
    (c : PlacementConditions true src before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (base n : Nat) : Bool :=
  match mapExtent src before.image.programs (base+n*24) 24 with
  | .error _ => false
  | .ok e => decide (mapped (segments (ContextReads.sourcePrograms c)) (base+n*24) 24 = .ok e.offset) &&
      rehomeSpan c e.offset 4 && (SymbolObservation.readCell src before.image.order
        before.image.dynamic.pool.offset before.image.dynamic.pool.size e.offset).isOk

theorem demand_of_ok
    (c : PlacementConditions true src before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (accept : demandOK c base n = true) : demandReady c base n := by
  unfold demandOK at accept
  split at accept
  · contradiction
  · rename_i extent read
    simp only [Bool.and_eq_true,decide_eq_true_eq] at accept
    refine ⟨extent,read,accept.1.1,accept.1.2,?_⟩
    cases h : SymbolObservation.readCell src before.image.order before.image.dynamic.pool.offset
      before.image.dynamic.pool.size extent.offset with
    | ok cell => exact ⟨cell,rfl⟩
    | error err => simp [h,Except.isOk,Except.toBool] at accept

set_option linter.concreteInstances false
variable [QueryPolicy]

def qualifyRehome (checkNames : Bool) (src : Buffer) (text : Text) :
    Except String (PLift (∃ result, TypedGapInsertion.realize src (some (.runpath,text)) = .ok result ∧
      geometry result.val = geometry src ∧ (checkNames = true → ∃ value, observe src = .ok value ∧ observe result.val = .ok value))) := do
  let b ← readBoundary src
  let programs := b.image.programs
  let (rx,ri) ← uniqueProgram programs (fun p => p.kind.val == 1 && p.flags.val == 5) "RX selection"
  let (rw,wi) ← uniqueProgram programs (fun p => p.kind.val == 1 && p.flags.val == 6) "RW selection"
  let (relro,li) ← uniqueProgram programs (fun p => p.kind.val == 0x6474e552) "RELRO selection"
  let (dyn,di) ← uniqueProgram programs (fun p => p.kind.val == 2) "DYNAMIC selection"
  let (sym,got,ss) ← PathWindowEdit.qualifiedSites src b
  let ps ← PathWindowEdit.poolSectionSite src b
  if h : sourcePlacement? true src b .runpath text rx rw relro dyn ri wi li di sym got ss ps = true then
    let u ← qualifyUseful h
    let v ← MonadAttach.attach (RuntimeRoles.discover src b.image.order programs b.image.dynamic.rows)
    let c := sourcePlacement_iff.mp h
    if yes : admitsRole c v.val.1 && admitsRole c v.val.2 then
      have mr := range_of_admits c (Bool.and_eq_true_iff.mp yes).1
      have pr := range_of_admits c (Bool.and_eq_true_iff.mp yes).2
      if want : checkNames = true then
        let rs := b.image.dynamic.rows
        let address ← MonadAttach.attach (RoleCore.required rs 6)
        if ent : selector rs 11 = .ok (some 24) then
          let groups := [optionRows v.val.1,optionRows v.val.2]
          if accepted : supported rs && groups.all (fun rows =>
              rows.all QueryPolicy.supported && (ordinals rows).all (demandOK c address.val)) then
            return ⟨by
              obtain ⟨profile,each⟩ := Bool.and_eq_true_iff.mp accepted
              obtain ⟨result,run,geo,names⟩ := public_queries h u.2.down v.property mr pr profile ent
                (required_selected address.property) (by
                  intro rows member
                  obtain ⟨types,ids⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp each rows member)
                  exact ⟨types,fun n hn => demand_of_ok c (List.all_eq_true.mp ids n hn)⟩)
              exact ⟨result,run,geo,fun _ => names⟩⟩
          else throw "unsupported relocation or consulted ordinal unavailable"
        else throw "DT_SYMENT must uniquely select 24"
      else
        return ⟨by
          obtain ⟨result,run,_,geo⟩ := public_role_geometry h u.2.down v.property mr pr
          exact ⟨result,run,geo,fun eq => (want eq).elim⟩⟩
    else throw "elected relocation range overlaps rehome writes or lacks unique planned LOAD"
  else throw "source placement"
end ElfDenotation.RelocationNames
