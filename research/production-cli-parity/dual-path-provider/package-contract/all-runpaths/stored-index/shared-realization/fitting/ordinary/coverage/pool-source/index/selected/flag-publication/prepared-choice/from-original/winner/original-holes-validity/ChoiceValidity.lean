import ClassNormal
import ClassDecision
import ReadWinner
import PreferredValid
import WireValidation
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image CLI PackageRpath.Publication Research.ProductionInsertion
open WinningValidity Moved.Publication
namespace Winner
attribute [local irreducible] classChoice validateBytes parse view View.runtimeCacheNotes
private theorem offeredValid (h : classOffer src raw = some x) : validateBytes x = .ok () := by
  unfold classOffer at h
  cases c : (classChoice src raw).toOption with
  | none => rw [c] at h; cases h
  | some proposal =>
    rw [c] at h
    change (guard (_ && _) >>= fun _ => some proposal) = some x at h
    cases v : validateBytes proposal with
    | error => rw [v] at h; cases h
    | ok result =>
      by_cases guardOK : proposal == src || (view src >>= (·.runtimeCacheNotes src)).toOption.any List.isEmpty
      · cases result; simp [v,guardOK,guard,Except.isOk,Except.toBool] at h; cases h; exact v
      · simp [v,guardOK,guard,Except.isOk,Except.toBool] at h; cases h

private theorem finalValid (h : Moved.Requested.validation clean=.ok clean) : validateBytes clean=.ok () := by
  unfold Moved.Requested.validation at h
  unfold validateBytes
  cases p : parse clean with
  | error => rw [p] at h; cases h
  | ok pe =>
    simp only [p, Except.mapError, bind, Except.bind] at h
    cases v : validateImageSections clean pe.elf with
    | error => rw [v] at h; cases h
    | ok u => cases u; exact v

def PublicValid (src raw : ByteArray) (s : PathNameSource) (pe : ParsedElf) (last : Prepared) : Prop :=
  ((FileTrailer.split src pe.elf).holes.filter (FileTrailer.hasData src)).isEmpty=true →
  ∀ (dest file : String) (o : Options) (before afterRead : Void IO.RealWorld),
    let a := forceArgs raw dest #[file]
    o.forceRpath=true → o.pageSize=none → IO.FS.readBinFile ⟨file⟩ before=.ok src afterRead →
    (∃ pair commitState, selected a o src raw pe last afterRead = .ok pair commitState ∧
      (Observed src raw s true pair ∧ IsWireLoadableBytes pair.1) ∧
      flagFile a o ⟨file⟩ before = commitPrepared a o ⟨file⟩ src pair commitState) ∨
    ∃ proposal e z, classOffer src raw = some proposal ∧
      Log.debug "using class-indexed DYNAMIC path realization" (outcome (preferredPathOutput a o src afterRead)).2 = .error e z ∧
      selected a o src raw pe last afterRead = .error e z ∧ flagFile a o ⟨file⟩ before = .error e z

def validFromOriginal (src raw : ByteArray) : E {r : Moved.Requested.Result src raw //
    ∃ pe, parse src=.ok pe ∧ PublicValid src raw r.move.before pe (r.move.clean,some r.move.clean)} := do
  let ⟨r,law⟩ ← Moved.Publication.normal src raw
  return ⟨r,by
    obtain ⟨pe,parsed,validated,prep,names,et,dispatch⟩ := law
    refine ⟨pe,parsed,?_⟩
    intro holes dest file o before after a force page read
    have srcLaw : Source src raw r.move.before o.forceRpath := force ▸ prep.source
    have finish {out pair} (pass : (pair.1 = out ∧ out ≠ src) ∧ Observed src raw r.move.before o.forceRpath pair)
        (v : ValidOrSame src out) : Observed src raw r.move.before o.forceRpath pair ∧ IsWireLoadableBytes pair.1 :=
      ⟨pass.2, (validateBytes_iff_wire _).mp (pass.1.1 ▸ v.resolve_left pass.1.2)⟩
    have last := finish (readFullAt srcLaw (prep.accepted dest #[file] o force)) (.inr (finalValid validated))
    have inp : ordinaryPathInput a src = pure pe := by
      have left {α β : Type} (x : α) (f : α → IO β) : (pure x >>= f) = f x := rfl
      simp [ordinaryPathInput,parsed,Except.mapError,names,et,IO.ofExcept,left]
    have result := qualifiedChooser a o ⟨file⟩ src raw pe _ after _ last (ValidOrSame src)
      (preferred inp (by rfl) (by rfl) srcLaw.original holes) (ordinary a (by rfl) o src false pe)
      (fun _ h => .inr (offeredValid h)) (fun _ _ v h => finish (readFullAt srcLaw h) v)
      (fun _ _ v h => finish (readWinnerAt srcLaw h) v)
    have call := dispatch dest file o before after force page read
    rw [← commitPair] at call
    rcases result with ⟨pair,u,runs,seen,commit⟩ | ⟨proposal,e,z,offer,failed,runs,work⟩
    · exact .inl ⟨pair,u,runs,force ▸ seen,call.trans commit⟩
    · exact .inr ⟨proposal,e,z,offer,failed,runs,call.trans work⟩⟩
end Winner
