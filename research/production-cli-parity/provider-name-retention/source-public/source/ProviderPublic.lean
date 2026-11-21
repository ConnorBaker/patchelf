import BareCommand
import ProviderSelected
import ProviderCommute
import PublicAction
import PathPhase
open Patchelf Elf CLI ClassView StoredNeeded MappedRequirements NeededReplacement VersionReference VersionWord.Joint ClassView.NeededRoleRows
namespace ProviderSource
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
structure Package (src dst : ByteArray) (ps : List Names) : Prop where
  names : ∃ before, (do (← view src).stringRoles src pathStringTag) = .ok before ∧
    (do (← view dst).stringRoles dst pathStringTag) = .ok (before.map (rawAction ps))
  replacement : Effect src dst ps
  foreignOps : retainForeignOperands src dst = .ok ()
  versions : ∃ s t, elect src = .ok (some s) ∧ elect dst = .ok (some t) ∧ s.objectData = t.objectData ∧
    meaning (t.roles.map (·.requirements)) [] = meaning (s.roles.map (·.requirements)) ps ∧
    ∀ r i, Mixed.atOrdinal t [] r i = (Mixed.atOrdinal s [] r i).map (mapBinding (rename ps))
def evidencePackage (o : Owner src) (e : Evidence src ps o.source before)
    (effect : Effect src (emit src e.ws) ps) : Package src (emit src e.ws) ps := by
  have eqs := e.versions
  change ((_ && (_ && (_ && _))) = true) at eqs
  simp only [Bool.and_eq_true] at eqs
  refine ⟨⟨before,e.oldRead,e.newRead⟩,effect,e.ops,o.source,e.target,o.elected,e.emitted,e.objs,(eq_of_beq eqs.1).symm,?_⟩
  intro r i
  rw [←Mixed.ordinal_action o.source r i ps]
  unfold Mixed.atOrdinal
  have slots : (o.source.meaning ps).2.2.2.2.2 = (e.target.meaning []).2.2.2.2.2 := eq_of_beq eqs.2.2.2
  rw [slots]

def Published (src old name : ByteArray) (request : Option ByteArray) : Prop :=
  ∃ dst, Package src dst [(old,name)] ∧ match request with
  | none => ∀ (file : System.FilePath) (opts : Options) {w w' : Void IO.RealWorld},
      IO.FS.readBinFile file w = .ok src w' →
      flagFile (bare old name) opts file w = Mixed.written (opts.outputPath.getD file) dst w'
  | some text => RoleRequest src dst (some (29,text)) [(old,name)] pathStringTag ∧
    ∀ (file : System.FilePath) (opts : Options) {w w' : Void IO.RealWorld},
      opts.forceRpath = false → IO.FS.readBinFile file w = .ok src w' →
      flagFile (Mixed.args text old name false) opts file w = (do
        Patchelf.Log.debug "using class-indexed DYNAMIC path realization"
        Mixed.written (opts.outputPath.getD file) dst
        if src != dst then warnKeptSymbol src dst) w'

def fromSource (src old name : ByteArray) (request : Option ByteArray) (codes : List Nat) :
    Except String (PLift (Published src old name request)) := do
  let ps := [(old,name)]
  let o ← owner src
  let ⟨before,e⟩ ← evidence src ps o codes
  let ⟨_,prior⟩ ← declined src old name o.source o.elected 4096
  let ⟨abi⟩ ← needProof (src[4]? = some 1 ∧ src[5]? = some 1 ∧ linuxMips32 src = false) "outside ELF32LE"
  let win := selected o e ⟨abi.1,abi.2.1⟩ prior
  let ⟨cache,os,os'⟩ ← Mixed.resources src e.ws
  match request with
  | none => return ⟨by
      refine ⟨_,evidencePackage o e e.nominal,?_⟩
      intro file opts w w' read
      rw [bareReached opts file old name read abi.1 win,barePublication opts file abi.2.2 old name cache e.ops]⟩
  | some text =>
    let req := some (29,text)
    let ⟨fixed⟩ ← Mixed.sameRunpath src text
    let ⟨ev,seen⟩ ← marked (PathOccurrences.evidence src text false)
    let .registered none := ev | throw "not a registered ordinary path"
    let ⟨active⟩ ← needProof (before.map observePathRole = before.map (PathRoleValue.request req [] ∘ observePathRole) ∧
      o.source.names.map observePathRole = o.source.names.map (PathRoleValue.request req [] ∘ observePathRole) ∧
      e.target.names = o.source.names.map (rawAction ps)) "source RUNPATH or projected four-tag frame differs"
    return ⟨by
      have n := ProviderCommute.grouped ps before before (before.map (rawAction ps)) req ((checker_iff ..).mpr active.1) rfl
      have f := ProviderCommute.grouped ps o.source.names o.source.names e.target.names req ((checker_iff ..).mpr active.2.1) active.2.2
      have nine : RoleRequest src (emit src e.ws) req ps pathStringTag := ⟨_,_,e.oldRead,e.newRead,(checker_iff ..).mp n⟩
      have four : RoleRequest src (emit src e.ws) req ps stringRefTag :=
        ⟨_,_,Mixed.names_of_elect o.elected,Mixed.names_of_elect e.emitted,(checker_iff ..).mp f⟩
      refine ⟨_,evidencePackage o e e.nominal,nine,?_⟩
      intro file opts w w' mode read
      rw [MixedStorage.reached text old name file read abi.1 opts mode (.earlier (fixed _ _) win)]
      obtain ⟨ss,l,r⟩ := cache
      rw [MixedStorage.publish text old name opts file mode abi.1 abi.2.2 seen ⟨ss,ss,l,r⟩ os os' four e.rel e.ops]
      rfl⟩
end ProviderSource
#print axioms ProviderSource.fromSource
