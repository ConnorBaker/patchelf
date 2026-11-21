import ProviderEffect
import NoEarlier
import BareCommand
open Patchelf Elf CLI ClassView StoredNeeded MappedRequirements NeededReplacement VersionWord.Joint ClassView.NeededRoleRows
namespace StandaloneProvider
open ProviderSource
theorem selected (o : Owner src) (e : Evidence src none ps o.source before)
    (endian : src[4]? = some 1 ∧ src[5]? = some 1)
    (prior : foreignReplaceWithSpelling src ps page = .error why) :
    checkedProvider src ps page = .ok (emit src e.ws) := by
  have old := e.oldRead
  simp only [observeRows,o.header,bind,Except.bind] at old
  unfold checkedProvider
  simp only [endian.1,endian.2,bne,beq_self_eq_true,Bool.not_true,Bool.false_or,Bool.false_eq_true,
    if_false,o.header,o.pages,Option.isSome_some,Bool.not_true,old,prior,bind,Except.bind]
  exact show Except.mapError (fun _ => why)
    (providerPathSpelling src none ps (fun out => callback src out none before ps) true) = _ by rw [e.alt]; rfl

def Publishes (src dst old name : ByteArray) : Prop :=
  (∃ before after, observeRows src = .ok before ∧ observeRows dst = .ok after ∧
    goal none [(old,name)] before after = true) ∧ Effect src dst [(old,name)] ∧
  retainRuntimeRelocations src dst = .ok () ∧ retainForeignOperands src dst = .ok () ∧
  (∃ s t, elect src = .ok (some s) ∧ elect dst = .ok (some t) ∧ s.objectData = t.objectData ∧
    (rolesMeaning s.view.format s.roles [(old,name)] == rolesMeaning t.view.format t.roles []) = true) ∧
  ∀ (file : System.FilePath) (opts : Options) {w w' : Void IO.RealWorld},
    IO.FS.readBinFile file w = .ok src w' →
    flagFile (bare old name) opts file w = Mixed.written (opts.outputPath.getD file) dst w'

def fromOriginal (src old name : ByteArray) (left right : Nat) (codes : List Nat) :
    Except String {dst // Publishes src dst old name} := do
  let o ← owner src
  let ⟨_,e⟩ ← evidence src none [(old,name)] o left right codes
  let ⟨_,prior⟩ ← declined src old name o.source o.elected 4096
  let ⟨abi⟩ ← needProof (src[4]? = some 1 ∧ src[5]? = some 1 ∧ linuxMips32 src = false) "outside ELF32LE"
  let ⟨cache,_,_⟩ ← Mixed.resources src e.ws
  let win := selected o e ⟨abi.1,abi.2.1⟩ prior
  return ⟨emit src e.ws, ⟨_,_,e.oldRead,e.newRead,e.good⟩,e.nominal,e.rel,e.ops,
    ⟨o.source,e.target,o.elected,e.emitted,e.objs,e.versions⟩,by
      intro file opts w w' original
      rw [bareReached opts file old name original abi.1 win,barePublication opts file abi.2.2 old name cache e.ops]⟩
end StandaloneProvider
#print axioms StandaloneProvider.fromOriginal
