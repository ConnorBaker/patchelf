import ClassPublic
import DataMiss
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image CLI PackageRpath.Publication Moved.Publication
namespace Winner

/-- Recover the unconditional pre-commit winner for the earlier class-refusal resources. -/
def onBlockedClass (src raw : ByteArray) : E {r : Moved.Requested.Result src raw //
    ∃ pe, parse src = .ok pe ∧
      ∀ (dest file : String) (o : Options) (before afterRead : Void IO.RealWorld),
        let a := forceArgs raw dest #[file]
        o.forceRpath=true → o.pageSize=none → IO.FS.readBinFile ⟨file⟩ before=.ok src afterRead →
        ∃ pair u, selected a o src raw pe (r.move.clean,some r.move.clean) afterRead = .ok pair u ∧
          Observed src raw r.move.before true pair ∧ flagFile a o ⟨file⟩ before=commitPrepared a o ⟨file⟩ src pair u} := do
  let ⟨r,law⟩ ← fromOriginal src raw
  let ⟨excluded⟩ ← blockedClass src raw r.move.before r.move.original (Moved.Requested.present r.move)
  return ⟨r,by
    obtain ⟨pe,parsed,work⟩ := law
    obtain ⟨why,noClass⟩ := excluded
    have none : classOffer src raw = Option.none := by simp [classOffer,noClass,Except.toOption]
    refine ⟨pe,parsed,?_⟩
    intro dest file opts w z a f p source
    rcases work dest file opts w z f p source with emitted | ⟨_,_,_,offer,_⟩
    · exact emitted
    · simp [none] at offer⟩
end Winner
