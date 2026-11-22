import TypedQualification
import AllClassRoute
import ClassDecision
open Patchelf Elf Encoder ClassView StoredNeeded MappedPathSet PoolSource I386Image CLI
open PackageRpath.Publication Moved.Publication Winner
namespace TypedPlaced

private def next (a b : Option (Except String α)) :=
  if a.any Except.isOk then a else Option.merge (fun p q => MonadExcept.orelse' p q) a b

private theorem oneOf (a b : Option (Except String α)) (h : next a b=some (.ok x)) :
    a=some (.ok x) ∨ b=some (.ok x) := by
  cases a with
  | none => cases b <;> exact Or.inr h
  | some a => cases a with
    | ok v => exact Or.inl h
    | error e => cases b with
      | none => cases h
      | some b => cases b with
        | error f => cases h
        | ok v => exact Or.inr h

private theorem wins (a : Option (Except String α)) (x : α) :
    ∃ y, next a (some (.ok x))=some (.ok y) := by
  rcases a with _ | ⟨_|k⟩ <;> exact ⟨_,rfl⟩

private theorem pool (src raw out : ByteArray) (o : Options) (e : ElfFile) (s : PathNameSource) (d file : String)
    (third : separateOrdinaryPool o src e raw=.ok out) (source : Winner.Source src raw s o.forceRpath)
    (ok : pathOrNeededBytes (forceArgs raw d #[file]) o src out=.ok (out,some out)) :
    ∃ last, movedPublication? (forceArgs raw d #[file]) o src e raw=some (.ok last) ∧
      Observed src raw s o.forceRpath last := by
  let accept := pathOrNeededBytes (forceArgs raw d #[file]) o src
  let attempt := fun k => (moveOrdinaryPool src e raw k).toOption.map accept
  have good (k p) (h : attempt k=some (.ok p)) : Observed src raw s o.forceRpath p := by
    obtain ⟨x,_,eq⟩ := Option.map_eq_some_iff.mp h
    exact readFull source eq
  let prior := next (attempt false) (attempt true)
  obtain ⟨p,chosen⟩ := wins prior (out,some out)
  have eq : movedPublication? (forceArgs raw d #[file]) o src e raw = next prior (some (.ok (out,some out))) := by
    simp only [movedPublication?,third,Except.toOption,Option.map_some,ok]
    rfl
  refine ⟨p,eq.trans chosen,?_⟩
  rcases oneOf _ _ chosen with first|final
  · exact (oneOf _ _ first).elim (good false p) (good true p)
  · cases final;exact readFull source ok

def fromOriginal (src raw : ByteArray) (o : Options) : E {out // ∃ s pe,
    pathNameSource src=.ok (some s) ∧ parse src=.ok pe ∧ separateOrdinaryPool o src pe.elf raw=.ok out ∧
    ImagePublic.Checked src raw out s ∧ ∀ (dest file : String) (w u : Void IO.RealWorld),
      let a := forceArgs raw dest #[file]
      IO.FS.readBinFile ⟨file⟩ w=.ok src u →
      ∃ last, movedPublication? a o src pe.elf raw=some (.ok last) ∧
      ((∃ p z, Winner.selected a o src raw pe last u=.ok p z ∧ Winner.Observed src raw s true p ∧ flagFile a o ⟨file⟩ w=commitPrepared a o ⟨file⟩ src p z) ∨
       ∃ c msg z, classOffer src raw=some c ∧
         Log.debug "using class-indexed DYNAMIC path realization" (outcome (preferredPathOutput a o src u)).2=.error msg z ∧
         Winner.selected a o src raw pe last u=.error msg z ∧ flagFile a o ⟨file⟩ w=.error msg z)} := do
  let ⟨pe,k⟩ ← getRead ((parse src).mapError parseErrorMessage)
  let parsed : parse src=.ok pe := by cases h : parse src <;> simp_all [Except.mapError]
  let ⟨some s,old⟩ ← getRead (pathNameSource src) | throw "missing original path roles"
  let ⟨out,third,law⟩ ← qualify src raw o pe s old
  let ⟨(),names⟩ ← getRead (commandSectionNames pe.elf)
  let ⟨spec⟩ ← demand (src[16]?=some 3 ∧ src[17]?=some 0 ∧ src[19]?=some 0 ∧
    raw.isEmpty=false ∧ pe.elf.header.objType=3 ∧ o.forceRpath=true ∧ o.pageSize=none) "ordinary AArch64 ET_DYN"
  return ⟨out,s,pe,old,parsed,third,law,by
    obtain ⟨_,_,_,_,_,srcLaw,accepted⟩ := law
    obtain ⟨kind,hi,hi',nz,et,force,page⟩ := spec
    have orig : Winner.Source src raw s o.forceRpath := force ▸ srcLaw
    intro d file w u a read
    have zero : (0 : UInt8) ∉ raw.data := by simpa using srcLaw.plain
    have movable : movablePath? a o src=some raw := by
      simp [a,movablePath?,forceArgs,FlagArgs.ordinaryPathSet,FlagArgs.has,FlagArgs.pathValue,
        List.lookup,guard,srcLaw.cls,srcLaw.little,kind,hi,srcLaw.machine,hi',nz,zero,force]
    obtain ⟨last,run,ok⟩ := pool src raw out o pe.elf s d file third orig (accepted d #[file] o force).1
    have dispatch := oncePrepared src raw d file o pe w u read srcLaw.cls srcLaw.little force page movable rfl parsed names et run
    have selected := chooser a o ⟨file⟩ src raw pe last u _ ok (fun _ _ h => readFull orig h) (fun _ _ h => readWinner orig h)
    refine ⟨last,run,?_⟩
    rcases selected with ⟨p,z,took,kept,final⟩ | ⟨c,msg,z,offer,err,took,final⟩
    · exact Or.inl ⟨p,z,took,force ▸ kept,dispatch.trans final⟩
    · exact Or.inr ⟨c,msg,z,offer,err,took,dispatch.trans final⟩⟩
end TypedPlaced
