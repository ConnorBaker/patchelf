import Normal
import Choice
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image CLI PackageRpath.Publication
namespace Winner

/-- On a successful input read, the pre-write interpretation returns a concrete pair.
    The command then has exactly the effects of committing it at that state. -/
def Public (src raw : ByteArray) (s : PathNameSource) (pe : ParsedElf) (last : Prepared) : Prop :=
  ∀ (dest file : String) (o : Options) (before afterRead : Void IO.RealWorld),
    let a := forceArgs raw dest #[file]
    o.forceRpath=true → o.pageSize=none → IO.FS.readBinFile ⟨file⟩ before=.ok src afterRead →
    ∃ pair commitState, selected a o src pe last afterRead = .ok pair commitState ∧
      Observed src raw s true pair ∧ flagFile a o ⟨file⟩ before = commitPrepared a o ⟨file⟩ src pair commitState

def fromOriginal (src raw : ByteArray) : E {r : Moved.Requested.Result src raw //
    ∃ pe, parse src=.ok pe ∧ Public src raw r.move.before pe (r.move.clean,some r.move.clean)} := do
  let ⟨r,law⟩ ← Moved.Publication.normal src raw
  return ⟨r,by
    obtain ⟨pe,parsed,_,prep,dispatch⟩ := law
    refine ⟨pe,parsed,?_⟩
    intro dest file o before after a force page read
    have srcLaw : Source src raw r.move.before o.forceRpath := force ▸ prep.source
    have last := readFull srcLaw (prep.accepted dest #[file] o force)
    obtain ⟨pair,u,runs,seen,commit⟩ := chooser a o ⟨file⟩ src pe _ after _ last
      (fun _ _ h => readFull srcLaw h) (fun _ _ h => readWinner srcLaw h)
    refine ⟨pair,u,runs,force ▸ seen,?_⟩
    rw [commitPair] at commit
    exact (dispatch dest file o before after force page read).trans commit⟩
end Winner
