import PoolRemovalComposition
import RehomeSymbolClear
namespace ElfDenotation.ThreePolicyRemoval
open Growth LocalRoles RoleCore SharedDocument DirectBoundary TypedGapInsertion GapInsertion
open UsefulConstruction VersionWindowReplay RehomeReferences RehomeRemoval CommonRemoval
theorem rehome_plan (h : sourcePlacement? true src old .runpath text rx rw relro dyn ri wi li di sym got ss ps = true)
    (u : UsefulInsertion (sourcePlacement_iff.mp h) watch)
    (geometry : Geometry (sourcePlacement_iff.mp h))
    (symbols : SymbolClear old (versionLocations (sourcePlacement_iff.mp h)).1
      (versionLocations (sourcePlacement_iff.mp h)).2 (requestedDynamicSize old .runpath text-16) = true) :
    ∃ r, TypedGapInsertion.realize src (some (.runpath,text)) = .ok r ∧ Nonempty (Plan r.val) := by
  let c := sourcePlacement_iff.mp h
  obtain ⟨w,scheduled,built,b,read,_,header,action,offset,_,_,pool,meaning,_,_,_,_,cells⟩ :=
    construct_boundary c u.document u.symbols u.hashes u.definitions
  obtain ⟨chosen,choose,_,_,wide,_⟩ := (GapProgramAction.action_geometry c action u.document.poolNoWrap).2.2
  have owner : b.image.layout.program = chosen := by simpa using b.image.layout.programSelected.symm.trans choose
  have width : b.image.layout.program.fileSize.val = requestedDynamicSize old .runpath text := owner ▸ wide
  obtain ⟨first,tail,resource⟩ := leading c geometry b header offset width pool meaning
  obtain ⟨ctx,_,clear⟩ := constructed_first_clear c u.document u.symbols w scheduled b _ _ _ header
    (congrArg SharedDynamicFormat.PoolData.offset pool) cells offset (congrArg (·-16) width) symbols
  obtain ⟨r,run⟩ := realize_useful h watch u
  have target := emitted old u.elected built b run
  exact ⟨r,run,target ▸ ⟨.leading ctx b first tail read resource clear⟩⟩

/-- No spare-capacity premise. Every earlier successful pool branch has its own inverse. -/
def RehomeReady (src : Buffer) (text : Text) : Prop :=
  ∃ old rx rw relro dyn ri wi li di sym got ss ps watch,
    ∃ h : sourcePlacement? true src old .runpath text rx rw relro dyn ri wi li di sym got ss ps = true,
      let c := sourcePlacement_iff.mp h
      UsefulInsertion c watch ∧ Geometry c ∧ SymbolClear old (versionLocations c).1
        (versionLocations c).2 (requestedDynamicSize old .runpath text-16) = true

def Useful (src : Buffer) (text : Text) : Prop :=
  SymbolRunpathChoice.Useful src text ∨ (RehomeReady src text ∧ ∃ q, RehomeChoice.qualify src text = .ok q)

/-- Source conditions imply actual automatic dispatch, fresh standalone removal, and restoration. -/
theorem compose (useful : Useful src text) :
    ∃ set, RehomeChoice.set src text = .ok set ∧ ∃ del, StableRemoval.remove set.target = .ok del ∧
      SymbolRunpathChoice.observe del.target = SymbolRunpathChoice.observe src := by
  cases pool : SymbolRunpathChoice.set src text with
  | ok r =>
    let set : RehomeChoice.Result src text := ⟨r.target,.pool r.policy,r.effect⟩
    exact ⟨set,by simp [RehomeChoice.set,RehomeChoice.setWith,pool,set],
      after_set set (AppendedRemoval.current_plan pool)⟩
  | error msg =>
    obtain first | ⟨ready,q,found⟩ := useful
    · have good := SymbolRunpathChoice.accepts_iff.mpr first
      simp [pool,Except.isOk,Except.toBool] at good
    obtain ⟨old,_,_,_,_,_,_,_,_,_,_,_,_,_,h,u,g,s⟩ := ready
    obtain ⟨r,built,plan⟩ := rehome_plan h u g s
    let set := RehomeChoice.fromQualified q
    have target : set.target=r.val := by
      unfold set RehomeChoice.fromQualified
      split <;> rename_i v eq
      · simp [built] at eq
      · cases Except.ok.inj (built.symm.trans eq); rfl
    exact ⟨set,by simp [set,RehomeChoice.set,RehomeChoice.setWith,pool,found,Except.map],
      after_set set (target ▸ plan)⟩
end ElfDenotation.ThreePolicyRemoval
