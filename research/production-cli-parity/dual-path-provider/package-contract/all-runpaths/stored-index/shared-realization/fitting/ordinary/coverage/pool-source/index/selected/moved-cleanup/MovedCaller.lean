import MovedSchedule
import Patchelf.CLI.Flags
open Patchelf Elf ClassView StoredNeeded MappedPathSet PoolSource PoolIndex I386Image Staged
namespace Moved

def afterCleanup (input : ByteArray) (e : ElfFile) (raw : ByteArray)
    (source : PathNameSource) (clean : ByteArray) : E ByteArray := do
  let out ← check input source raw true clean
  let body := (FileTrailer.split input e).body.size
  need (out.size == input.size && out.extract body out.size == input.extract body input.size)
    "pool move changes file trailer"
  let pe ← (parse out).mapError (fun err => (ValidateFailure.parseFailed err).message)
  let _ ← (validateImageSections out pe.elf).mapError (·.message)
  need ((ResolutionCache.cacheOwner out pe.elf).toOption == some none)
    "pool move requires emitted cache absence"
  return out

structure Result (src raw : ByteArray) where
  middle : ByteArray
  clean : ByteArray
  before : PathNameSource
  occurrences : Occurrences
  words : Words
  protectedRanges : List Span
  target : PathNameSource
  targetSeen : pathNameSource middle=.ok (some target)
  priorWords : Words
  raw_eq : middle=emit src priorWords
  cleanStage : clean=emit middle words
  original : pathNameSource src = .ok (some before)
  moved : moveRawPool src before raw true = .ok middle
  cleanup : MappedPathSet.cleanup src before middle (moved := true) = .ok clean
  writes : ∀ w ∈ words, w.1.bytes clean = w.2
  keeps : ∀ r ∈ protectedRanges, r.bytes clean = r.bytes middle
  reached : ∃ pe, parse src=.ok pe ∧ CLI.moveOrdinaryPool src pe.elf raw=afterCleanup src pe.elf raw before clean

def Result.combinedWords (r : Result src raw) := r.words ++ r.priorWords

theorem Result.clean_eq (r : Result src raw) : r.clean=emit src r.combinedWords := by
  rw [r.cleanStage,r.raw_eq]
  simp only [Result.combinedWords,emit,List.foldr_append]

def fromSource (src raw : ByteArray)
    (forecast : {s : Start src raw true} → (q : Second s) → (c : Context q) →
      E {spans // versionResources q.result c.target=.ok spans}) : E (Result src raw) := do
  match parsed : parse src with
  | .error err => throw (ValidateFailure.parseFailed err).message
  | .ok pe =>
    let ⟨cache⟩ ← demand ((ResolutionCache.cacheOwner src pe.elf).toOption == some none) "original cache"
    let ⟨arch⟩ ← demand (pe.elf.header.machine == 183) "unsupported machine"
    match valid : (validateImageSections src pe.elf).mapError (·.message) with
    | .error msg => throw msg
    | .ok _ =>
      let s ← start src raw true
      let ⟨ok⟩ ← demand (supported s.source true=true) "original tags"
      let q ← PoolIndex.enroll s
      let ⟨mv⟩ ← complete q
      let c ← context q
      let a ← schedule q c ok (forecast q c)
      have lic : Licensed q.result a.words a.reads := by
        rw [result_combined q]; exact license_eq.mp a.license
      return ⟨q.result, emit q.result a.words,s.source,a.occurrences,a.words,a.reads,
        c.target,c.seen,(combined q).words,result_combined q,rfl,s.original,mv,a.done,fun w hw=>emit_word lic hw,fun r hr=>emit_read lic hr,by
          refine ⟨pe,parsed,?_⟩
          unfold CLI.moveOrdinaryPool
          simp only [cache,arch,ClassView.need,valid,s.original,ok,mv,c.seen,c.allowed,a.done,
            ite_true,bind,Except.bind,pure,Except.pure]
          rfl⟩
end Moved
