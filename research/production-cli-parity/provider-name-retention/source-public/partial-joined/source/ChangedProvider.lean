import EarlierWorld
import MidSelect
import GroupPublication
open Patchelf Elf CLI ClassView StoredNeeded MappedRequirements NeededReplacement VersionWord.Joint ClassView.NeededRoleRows
namespace ProviderSource
def changedSource (src text old name : ByteArray) (left right : Nat) (codes : List Nat) :
    Except String {dst // PublishedAt src dst text old name} := do
  let ps := [(old,name)]
  let o ← owner src
  let ⟨before,e⟩ ← evidence src (some text) ps o left right codes
  let ⟨sw,first⟩ ← pathStage src text o
  let stage := emit src sw
  let ⟨valid⟩ ← needProof (Licensed src sw []) "invalid source SET cells"
  let predicted ← MixedStorage.whole src sw o valid
  let mid ← owner stage
  let ⟨win⟩ ← EarlierSource.winner stage text old name 4096
  let ⟨cond⟩ ← needProof (o.source.view.linuxI386 src = true ∧ stage[4]? = some 1 ∧ stage[5]? = some 1 ∧
    goal (some text) ps before (predicted.nine.map (rawAction ps)) = false) "earlier ARM already satisfies the original request"
  publication src text old name o e (by
    intro page
    obtain ⟨out,_,_,_,_,_,exec,⟨original,seen,chosen⟩,_⟩ := win
    have rows : observeRows stage = .ok predicted.nine := predicted.nineRead
    rw [rows] at seen
    cases seen
    have selected := preferred mid ⟨cond.2.1,cond.2.2.1⟩ rows exec chosen
    exact .earlier (first page false) selected (corrected o cond.1 e chosen cond.2.2.2))
end ProviderSource
#print axioms ProviderSource.changedSource
