import RehomeSequenceAdmission
namespace ElfDenotation.RelocationNames
open Growth LocalRoles RoleCore SharedDocument DirectBoundary GapInsertion TypedGapInsertion
open TypedRelocations NameOnly.RuntimeCore
open private uniqueProgram in RehomeChoice.readPlacement
set_option linter.concreteInstances false
private theorem map_bind' (x : Except ε α) (f : α → Except ε β) (g : β → γ) :
    (x >>= f).map g = (x >>= fun a => (f a).map g) := map_bind g x f
variable [QueryPolicy]
def priorSource (policy : InsertionContext.WatchPolicy) (src : Buffer) (text : Text) : Except String (SequencePlacementFor policy src text) := do
  let b ← readBoundary src
  let programs := b.image.programs
  let (rx,ri) ← uniqueProgram programs (fun p => p.kind.val == 1 && p.flags.val == 5) "RX selection"
  let (rw,wi) ← uniqueProgram programs (fun p => p.kind.val == 1 && p.flags.val == 6) "RW selection"
  let (relro,li) ← uniqueProgram programs (fun p => p.kind.val == 0x6474e552) "RELRO selection"
  let (dyn,di) ← uniqueProgram programs (fun p => p.kind.val == 2) "DYNAMIC selection"
  let (sym,got,ss) ← PathWindowEdit.qualifiedSites src b
  let ps ← PathWindowEdit.poolSectionSite src b
  if h : sourcePlacement? true src b .runpath text rx rw relro dyn ri wi li di sym got ss ps = true then
    let u ← qualifyUseful h policy
    let c := sourcePlacement_iff.mp h
    if extra : RehomeRemoval.Geometry c ∧ RehomeReferences.SymbolClear b (versionLocations c).1 (versionLocations c).2 (requestedDynamicSize b .runpath text-16) = true then
      let v ← MonadAttach.attach (RuntimeRoles.discover src b.image.order programs b.image.dynamic.rows)
      if _ranges : admitsRole c v.val.1 && admitsRole c v.val.2 then
        let rs := b.image.dynamic.rows
        let address ← MonadAttach.attach (RoleCore.required rs 6)
        if _entry : selector rs 11 = .ok (some 24) then
          let batches := [optionRows v.val.1,optionRows v.val.2]
          if _query : supported rs && batches.all (fun rows =>
              rows.all QueryPolicy.supported && (ordinals rows).all (demandOK c address.val)) then
            let budget := groupBudget (ContextReads.sourcePrograms c) address.val
              (versionLocations c).1.offset (requestedDynamicSize b .runpath text-16)
            if _groups : [roleGeometry v.val.1,roleGeometry v.val.2].all budget then
              return ⟨⟨b,rx,rw,relro,dyn,ri,wi,li,di,sym,got,ss,ps,u.1,h,u.2.down⟩,extra.1,extra.2⟩
            else throw "consulted table or symbol span overlaps future DYNAMIC removal"
          else throw "unsupported relocation or consulted ordinal unavailable"
        else throw "DT_SYMENT must uniquely select 24"
      else throw "relocation range unavailable"
    else throw "current-file removal geometry or symbol clearance"
  else throw "source placement"

private def suffix (p : RehomeChoice.PlacementFor policy src text) : Except String (SequencePlacementFor policy src text) := do
  let b := p.before
  let programs := b.image.programs
  let c := sourcePlacement_iff.mp p.placement
  if extra : RehomeRemoval.Geometry c ∧ RehomeReferences.SymbolClear b (versionLocations c).1 (versionLocations c).2 (requestedDynamicSize b .runpath text-16) = true then
    let v ← MonadAttach.attach (RuntimeRoles.discover src b.image.order programs b.image.dynamic.rows)
    if _ranges : admitsRole c v.val.1 && admitsRole c v.val.2 then
      let rs := b.image.dynamic.rows
      let address ← MonadAttach.attach (RoleCore.required rs 6)
      if _entry : selector rs 11 = .ok (some 24) then
        let batches := [optionRows v.val.1,optionRows v.val.2]
        if _query : supported rs && batches.all (fun rows =>
            rows.all QueryPolicy.supported && (ordinals rows).all (demandOK c address.val)) then
          let budget := groupBudget (ContextReads.sourcePrograms c) address.val
            (versionLocations c).1.offset (requestedDynamicSize b .runpath text-16)
          if _groups : [roleGeometry v.val.1,roleGeometry v.val.2].all budget then
            return ⟨p,extra.1,extra.2⟩
          else throw "consulted table or symbol span overlaps future DYNAMIC removal"
        else throw "unsupported relocation or consulted ordinal unavailable"
      else throw "DT_SYMENT must uniquely select 24"
    else throw "relocation range unavailable"
  else throw "current-file removal geometry or symbol clearance"

private theorem suffix_eq (policy : InsertionContext.WatchPolicy) (src : Buffer) (text : Text) :
    (prepareSequenceFor policy src text).map Prod.fst = (RehomeChoice.readPlacement policy src text >>= suffix) := by
  trans (do let a ← MonadAttach.attach (RehomeChoice.readPlacement policy src text); suffix a.val)
  · unfold prepareSequenceFor suffix
    simp only [map_bind',apply_dite (fun x => Except.map Prod.fst x)]
    rfl
  · exact WeaklyLawfulMonadAttach.attach_bind_val
theorem same_sequence_source (policy : InsertionContext.WatchPolicy) (src : Buffer) (text : Text) :
    (prepareSequenceFor policy src text).map Prod.fst = priorSource policy src text := by
  rw [suffix_eq]
  unfold priorSource RehomeChoice.readPlacement
  simp only [bind_assoc,apply_dite (fun x => x >>= suffix),pure_bind]
  rfl
end ElfDenotation.RelocationNames
