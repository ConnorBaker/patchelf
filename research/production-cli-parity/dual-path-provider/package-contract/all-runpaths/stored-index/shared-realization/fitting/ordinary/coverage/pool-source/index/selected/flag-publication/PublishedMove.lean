import SuccessfulMove
import MovedPublish
import ClassMiss
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image CLI PackageRpath.Publication
namespace Moved.Publication

def Reached (src raw out : ByteArray) (pe : ParsedElf) : Prop :=
  ∀ (dest file : String) (opts : Options) (w first second last : Void IO.RealWorld),
    opts.forceRpath=true → opts.pageSize=none → IO.FS.readBinFile ⟨file⟩ w=.ok src first →
    (∃ err, preferredPathOutput (forceArgs raw dest #[file]) opts src first=.error err second) →
    (∃ err, ordinaryPathBody (forceArgs raw dest #[file]) opts src false pe second=.error err last) →
    flagFile (forceArgs raw dest #[file]) opts ⟨file⟩ w =
      (do writeOutput (opts.outputPath.getD ⟨file⟩) out; warnKeptSymbol src out : IO Unit) last

/-- Derive the moving action and its publication from original resources.
    Original slot and pool constraints settle the middle class alternative. -/
def command (src raw : ByteArray) : E {r : Requested.Result src raw //
    ∃ pe, parse src=.ok pe ∧ moveOrdinaryPool src pe.elf raw=.ok r.move.clean ∧ Reached src raw r.move.clean pe} := do
  let ⟨r,moved⟩ ← Requested.succeed src raw
  let ⟨publish⟩ ← write r
  let ⟨classMiss⟩ ← blockedClass src raw r.move.before r.move.original (Requested.present r.move)
  match parsed : parse src with
  | .error err => throw (ValidateFailure.parseFailed err).message
  | .ok pe =>
    let ⟨(),names⟩ ← getRead (commandSectionNames pe.elf)
    let ⟨facts⟩ ← demand (src[4]?=some 2 ∧ src[5]?=some 1 ∧ raw.isEmpty=false ∧
      raw.data.contains 0=false ∧ pe.elf.header.objType=3) "expected native ELF64 DSO and plain nonempty SET"
    return ⟨r,by
      obtain ⟨p,old,passed⟩ := moved
      rw [parsed] at old
      cases old
      obtain ⟨classError,classed⟩ := classMiss
      exact ⟨pe,rfl,passed,fun dest file opts w first second last force page read ⟨p,prefer⟩ ⟨t,typed⟩ =>
        (dispatch src raw r.move.clean dest file opts pe w first second last read facts.1 facts.2.1 force page
          facts.2.2.2.1 facts.2.2.1 ⟨p,classError,t,prefer,classed,typed⟩ parsed names facts.2.2.2.2 passed).trans
          (congrFun (publish dest #[file] opts ⟨file⟩ force) last)⟩⟩
end Moved.Publication
