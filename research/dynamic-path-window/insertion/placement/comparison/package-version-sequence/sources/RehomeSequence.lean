import RehomeSequenceAdmission
import RolePlacementOperations
namespace ElfDenotation.RelocationNames
open Growth LocalRoles RoleCore TypedGapInsertion
local instance : QueryPolicy := aarch64Names

/-- Original automatic qualification, path/declared-name meaning, retained relocations
and independent next-operation qualification all refer to the same actual middle. -/
theorem sequence_effect (h : RehomeAndRemove src text) :
    (∃ q, RehomeChoice.qualify src text = .ok q) ∧
    ∃ r, TypedGapInsertion.realize src (some (.runpath,text)) = .ok r ∧
      SymbolRunpathChoice.Effect src r.val text ∧ RolePlacementOperations.Preserved src r.val ∧
      ∃ evidence, qualifyRemove r.val = .ok evidence := by
  obtain ⟨proof,accepted,r,run,ready⟩ := h
  obtain ⟨s,ok,geo,queries⟩ := proof.down
  cases Except.ok.inj (ok.symm.trans run)
  exact ⟨original_qualified accepted,_,run,strong_of_qualified accepted run,⟨geo,queries rfl⟩,ready⟩

structure Sequence (src : Buffer) (text : Text) where
  middle : Buffer
  output : Buffer
  produced : ∃ r, TypedGapInsertion.realize src (some (.runpath,text)) = .ok r ∧ middle=r.val
  removed : ∃ r, RolePlacementOperations.remove middle = .ok r ∧ output=r.val.target
  setEffect : SymbolRunpathChoice.Effect src middle text
  restored : SymbolRunpathChoice.observe output = SymbolRunpathChoice.observe src
  middleRoles : RolePlacementOperations.Preserved src middle
  finalRoles : RolePlacementOperations.Preserved src output

def runPrepared (src : Buffer) (text : Text) (h : RehomeAndRemove src text) : Except String (Sequence src text) := do
  let r ← MonadAttach.attach (TypedGapInsertion.realize src (some (.runpath,text)))
  let d ← MonadAttach.attach (RolePlacementOperations.remove r.val.val)
  return ⟨r.val.val,d.val.val.target,⟨r.val,r.property,rfl⟩,⟨d.val,d.property,rfl⟩,by
    obtain ⟨_,s,ok,eff,_⟩ := sequence_effect h
    cases Except.ok.inj (ok.symm.trans r.property)
    exact eff,by
    obtain ⟨_,s,ok,eff,_⟩ := sequence_effect h
    cases Except.ok.inj (ok.symm.trans r.property)
    exact RehomeRemoval.restoration eff d.val.val.effect,by
    obtain ⟨_,s,ok,_,obs,_⟩ := sequence_effect h
    cases Except.ok.inj (ok.symm.trans r.property)
    exact obs,by
    obtain ⟨_,s,ok,_,⟨g,x,a,b⟩,_⟩ := sequence_effect h
    cases Except.ok.inj (ok.symm.trans r.property)
    obtain ⟨k,y,u,v⟩ := d.val.property
    cases Except.ok.inj (b.symm.trans u)
    exact ⟨k.trans g,_,a,v⟩⟩

def runSequence (src : Buffer) (text : Text) : Except String (Sequence src text) := do
  let h ← qualifySequence src text
  runPrepared src text h.down

theorem sequence_admitted (found : qualifySequence src text = .ok evidence) :
    ∃ result, runSequence src text = .ok result := by
  obtain ⟨_,r,ok,_,_,e,admitted⟩ := sequence_effect evidence.down
  have good := RolePlacementOperations.remove_admitted admitted
  cases removed : RolePlacementOperations.remove r.val with
  | error err => simp [removed,Except.isOk,Except.toBool] at good
  | ok result =>
    simp only [runSequence,runPrepared,found,SharedLoadGeometry.attach_ok _ ok,SharedLoadGeometry.attach_ok _ removed,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
    exact ⟨_,rfl⟩
end ElfDenotation.RelocationNames
