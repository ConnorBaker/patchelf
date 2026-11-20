import RehomeSymbolClear
import RehomeRemovalDispatch
namespace ElfDenotation.RehomeRemoval
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore DirectBoundary GapInsertion TypedGapInsertion
open NameOnly.RuntimeCore UsefulConstruction VersionWindowReplay RehomeReferences CommonRemoval

structure Resources
    (c : PlacementConditions true src old .runpath text rx rw relro dyn ri wi li di sym got ss ps) : Prop where
  tight : tight old
  geometry : Geometry c
  symbols : SymbolClear old (versionLocations c).1 (versionLocations c).2
    (requestedDynamicSize old .runpath text-16) = true

local instance (b : Boundary src) : Decidable (tight b) := by unfold tight; infer_instance

instance : Decidable (Resources c) :=
  decidable_of_iff (tight _ ∧ Geometry c ∧ SymbolClear _ (versionLocations c).1 (versionLocations c).2 _ = true)
    ⟨fun p => ⟨p.1,p.2.1,p.2.2⟩,fun g => ⟨g.tight,g.geometry,g.symbols⟩⟩

theorem remove_plan (h : sourcePlacement? true src old .runpath text rx rw relro dyn ri wi li di sym got ss ps = true)
    (u : UsefulInsertion (sourcePlacement_iff.mp h) watch)
    (extra : Resources (sourcePlacement_iff.mp h)) :
    ∃ r, TypedGapInsertion.realize src (some (.runpath,text)) = .ok r ∧ Nonempty (Plan r.val) := by
  let c := sourcePlacement_iff.mp h
  obtain ⟨w,scheduled,built,b,read,_,header,action,offset,_,_,pool,meaning,_,_,_,_,cells⟩ :=
    construct_boundary c u.document u.symbols u.hashes u.definitions
  obtain ⟨chosen,choose,_,_,wide,_⟩ := (GapProgramAction.action_geometry c action u.document.poolNoWrap).2.2
  have owner : b.image.layout.program = chosen := by simpa using b.image.layout.programSelected.symm.trans choose
  have width : b.image.layout.program.fileSize.val = requestedDynamicSize old .runpath text := owner ▸ wide
  obtain ⟨first,tail,resource⟩ := leading c extra.geometry b header offset width pool meaning
  obtain ⟨ctx,_,clear⟩ := constructed_first_clear c u.document u.symbols w scheduled b _ _ _ header
    (congrArg SharedDynamicFormat.PoolData.offset pool) cells offset (congrArg (·-16) width) extra.symbols
  obtain ⟨r,run⟩ := realize_useful h watch u
  have target := emitted old u.elected built b run
  exact ⟨r,run,target ▸ ⟨.leading ctx b first tail read resource clear⟩⟩

def Ready (src : Buffer) (text : Text) : Prop :=
  ∃ old rx rw relro dyn ri wi li di sym got ss ps watch,
    ∃ h : sourcePlacement? true src old .runpath text rx rw relro dyn ri wi li di sym got ss ps = true,
      UsefulInsertion (sourcePlacement_iff.mp h) watch ∧ Resources (sourcePlacement_iff.mp h)

/-- Automatic standalone removal receives only the newly emitted ELF. -/
theorem composeWith (ready : Ready src text) (qualification : fallback () = .ok q) :
    ∃ set, RehomeChoice.setWith src text fallback = .ok set ∧
      ∃ del, StableRemoval.remove set.target = .ok del ∧
        SymbolRunpathChoice.observe del.target = SymbolRunpathChoice.observe src := by
  obtain ⟨old,_,_,_,_,_,_,_,_,_,_,_,_,_,h,u,e⟩ := ready
  obtain ⟨result,built,plan⟩ := remove_plan h u e
  obtain ⟨set,run,eq⟩ := dispatched old e.tight q qualification built
  exact ⟨set,run,after_set set (eq ▸ plan)⟩

theorem compose (ready : Ready src text) (discovered : RehomeChoice.qualify src text = .ok q) :
    ∃ set, RehomeChoice.set src text = .ok set ∧ ∃ del, StableRemoval.remove set.target = .ok del ∧
      SymbolRunpathChoice.observe del.target = SymbolRunpathChoice.observe src :=
  composeWith (fallback:=fun _ => RehomeChoice.qualify src text) ready discovered
end ElfDenotation.RehomeRemoval
