import ClassNormal
import ClassDecision
import ReadWinner
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image CLI PackageRpath.Publication
namespace Winner

/-- After the original read the chooser returns a qualifying pair or its reached class log error.
    A returned pair is committed at the state reached by the chooser. -/
def Public (src raw : ByteArray) (s : PathNameSource) (pe : ParsedElf) (last : Prepared) : Prop :=
  ∀ (dest file : String) (o : Options) (before afterRead : Void IO.RealWorld),
    let a := forceArgs raw dest #[file]
    o.forceRpath=true → o.pageSize=none → IO.FS.readBinFile ⟨file⟩ before=.ok src afterRead →
    (∃ pair commitState, selected a o src raw pe last afterRead = .ok pair commitState ∧
      Observed src raw s true pair ∧ flagFile a o ⟨file⟩ before = commitPrepared a o ⟨file⟩ src pair commitState) ∨
    ∃ proposal e z, Moved.Publication.classOffer src raw = some proposal ∧
      Log.debug "using class-indexed DYNAMIC path realization" (Moved.Publication.outcome (preferredPathOutput a o src afterRead)).2 = .error e z ∧
      selected a o src raw pe last afterRead = .error e z ∧ flagFile a o ⟨file⟩ before = .error e z

def fromOriginal (src raw : ByteArray) : E {r : Moved.Requested.Result src raw //
    ∃ pe, parse src=.ok pe ∧ Public src raw r.move.before pe (r.move.clean,some r.move.clean)} := do
  let ⟨r,law⟩ ← Moved.Publication.normal src raw
  return ⟨r,by
    obtain ⟨pe,parsed,_,prep,dispatch⟩ := law
    refine ⟨pe,parsed,?_⟩
    intro dest file o before after a force page read
    have srcLaw : Source src raw r.move.before o.forceRpath := force ▸ prep.source
    have last := readFull srcLaw (prep.accepted dest #[file] o force)
    have result := chooser a o ⟨file⟩ src raw pe _ after _ last
      (fun _ _ h => readFull srcLaw h) (fun _ _ h => readWinner srcLaw h)
    have call := dispatch dest file o before after force page read
    rw [← commitPair] at call
    rcases result with ⟨pair,u,runs,seen,commit⟩ | ⟨proposal,e,z,offer,failed,runs,work⟩
    · exact .inl ⟨pair,u,runs,force ▸ seen,call.trans commit⟩
    · exact .inr ⟨proposal,e,z,offer,failed,runs,call.trans work⟩⟩
end Winner
