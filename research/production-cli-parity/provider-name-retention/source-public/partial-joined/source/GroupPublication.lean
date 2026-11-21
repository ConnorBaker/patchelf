import PublicAction
import OriginalRetry
import StandaloneProvider
import PathPhase
open Patchelf Elf CLI ClassView StoredNeeded MappedRequirements NeededReplacement VersionReference VersionWord.Joint ClassView.NeededRoleRows
namespace ProviderSource
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
def PublishedAt (src dst path old name : ByteArray) : Prop :=
  let ps := [(old,name)]
  (∃ before fresh, observeRows src = .ok before ∧ observeRows dst = .ok fresh ∧ goal (some path) ps before fresh = true) ∧
  Effect src dst ps ∧ retainRuntimeRelocations src dst = .ok () ∧ retainForeignOperands src dst = .ok () ∧
  (∃ s t, elect src = .ok (some s) ∧ elect dst = .ok (some t) ∧ s.objectData = t.objectData ∧
    meaning (t.roles.map (·.requirements)) [] = meaning (s.roles.map (·.requirements)) ps ∧
    ∀ r i, Mixed.atOrdinal t [] r i = (Mixed.atOrdinal s [] r i).map (mapBinding (rename ps))) ∧
  ∀ (file : System.FilePath) (opts : Options) {w w' : Void IO.RealWorld}, opts.forceRpath = false →
    IO.FS.readBinFile file w = .ok src w' →
    flagFile (Mixed.args path old name false) opts file w = (do
      Patchelf.Log.debug "using class-indexed DYNAMIC path realization"
      Mixed.written (opts.outputPath.getD file) dst
      if src != dst then warnKeptSymbol src dst) w'
def publication (src text old name : ByteArray) {planPath} (o : Owner src)
    (e : Evidence src planPath [(old,name)] o.source before)
    (picked : ∀ page, MixedStorage.Choice src text old name page (emit src e.ws) true) :
    Except String {dst // PublishedAt src dst text old name} := do
  let ps := [(old,name)]
  let ⟨ev,seen⟩ ← marked (PathOccurrences.evidence src text false)
  let .registered none := ev | throw "not a registered ordinary path"
  let ⟨abi⟩ ← needProof (src[4]? = some 1 ∧ linuxMips32 src = false) "outside ELF32"
  let ⟨rights⟩ ← needProof (goal (some text) ps before e.after = true ∧
    e.target.names.map observePathRole = o.source.names.map (PathRoleValue.request (some (29,text)) ps ∘ observePathRole))
    "source role projections do not realize grouped request"
  let ⟨cache,os,os'⟩ ← Mixed.resources src e.ws
  return ⟨emit src e.ws,by
    have four : RoleRequest src (emit src e.ws) (some (29,text)) ps stringRefTag :=
      ⟨_,_,Mixed.names_of_elect o.elected,Mixed.names_of_elect e.emitted,rights.2⟩
    have eqs := e.versions
    change ((_ && (_ && (_ && _))) = true) at eqs
    simp only [Bool.and_eq_true] at eqs
    refine ⟨⟨_,_,e.oldRead,e.newRead,rights.1⟩,e.nominal,e.rel,e.ops,
      ⟨o.source,e.target,o.elected,e.emitted,e.objs,(eq_of_beq eqs.1).symm,?_⟩,?_⟩
    · intro r i
      rw [←Mixed.ordinal_action o.source r i ps]
      unfold Mixed.atOrdinal
      have slots : (o.source.meaning ps).2.2.2.2.2 = (e.target.meaning []).2.2.2.2.2 := eq_of_beq eqs.2.2.2
      rw [slots]
    · intro file opts w w' mode read
      rw [MixedStorage.reached text old name file read abi.1 opts mode (picked _)]
      obtain ⟨ss,l,r⟩ := cache
      rw [MixedStorage.publish text old name opts file mode abi.1 abi.2 seen ⟨ss,ss,l,r⟩ os os' four e.rel e.ops]
      rfl⟩
def sameSource (src text old name : ByteArray) (left right : Nat) (codes : List Nat) :
    Except String {dst // PublishedAt src dst text old name} := do
  let ps := [(old,name)]
  let o ← owner src
  let ⟨before,e⟩ ← evidence src none ps o left right codes
  let ⟨_,prior⟩ ← declined src old name o.source o.elected 4096
  let ⟨conditions⟩ ← needProof (src[4]? = some 1 ∧ src[5]? = some 1 ∧ o.source.view.linuxI386 src = true ∧
    goal (some text) ps before e.after = true) "original RUNPATH differs"
  let ⟨fixed⟩ ← Mixed.sameRunpath src text
  have selected := StandaloneProvider.selected o e ⟨conditions.1,conditions.2.1⟩ prior
  have ck := callback_ok e.oldRead e.newRead conditions.2.2.2
  have accepted : originalProviderSet src (emit src e.ws) text ps false true = .ok (emit src e.ws) := by
    rw [originally o conditions.2.2.1 e.oldRead,ck]
  publication src text old name o e (fun pg => .earlier (fixed pg false) selected accepted)
end ProviderSource
#print axioms ProviderSource.sameSource
