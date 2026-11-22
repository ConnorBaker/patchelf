import Registered
import SupportedFinish
import CleanupWords
import ActualRoles
import SourceSuffix
import PolicySupport
import ImageOS
open Patchelf Elf ClassView MappedPathSet StoredNeeded I386Image PoolSource CLI
namespace OrdinaryImage

def finalValidation (out : ByteArray) : E ByteArray := do
  let pe ← (parse out).mapError (fun err => (ValidateFailure.parseFailed err).message)
  let _ ← (validateImageSections out pe.elf).mapError (·.message)
  need ((ResolutionCache.cacheOwner out pe.elf).toOption == some none)
    "pool move requires emitted cache absence"
  return out

attribute [local irreducible] check PathOccurrences.check cleanup pathNameSource supported parse validateImageSections ResolutionCache.cacheOwner keepsPathSuffix

private theorem actual (src raw : ByteArray) (e : ElfFile) (s t : PathNameSource)
    (f : PathNameSource → E ByteArray) (mid out : ByteArray)
    (cache : ((ResolutionCache.cacheOwner src e).toOption==some none)=true)
    (arch : (e.header.machine==183)=true) (valid : (validateImageSections src e).mapError (·.message)=.ok ())
    (old : pathNameSource src=.ok (some s)) (first : supported s true=true)
    (place : f s=.ok mid) (fresh : pathNameSource mid=.ok (some t)) (second : supported t true=true)
    (clean : cleanup src s mid (moved:=true)=.ok out)
    (checked : PathOccurrences.check src s raw false out=.ok out)
    (tail : keepsPathSuffix src e out=true) :
    moveOrdinaryPoolUsing src e raw f true false=finalValidation out := by
  unfold moveOrdinaryPoolUsing
  simp only [cache,arch,valid,old,first,place,fresh,second,clean,checked,tail,need,Bool.true_or, Bool.true_and,
    if_true,Bool.false_eq_true,if_false,bind,Except.bind,pure,Except.pure]
  rfl

structure Result (src raw : ByteArray) where
  cut : OriginalField.Cut src raw
  final : Moved.Image src
  same : final.before=cut.roles
  retained : Observed src raw final.clean cut.roles
  stage : separateOrdinaryPool {} src cut.parsed.elf raw false=finalValidation final.clean

def cleanFrom (src raw : ByteArray) (c : OriginalField.Cut src raw) (typed : c.image.IsValid) : E (Result src raw) := do
  let e := c.parsed.elf
  let s := c.roles
  let ⟨cache⟩ ← demand ((ResolutionCache.cacheOwner src e).toOption == some none) "original cache"
  let ⟨arch⟩ ← demand (e.header.machine==183) "original machine"
  let ⟨(),valid⟩ ← getRead ((validateImageSections src e).mapError (·.message))
  let ⟨sb⟩ ← demand (supported s true=true) "unsupported original roles"
  let ⟨m,same,tail,place⟩ ← OriginalField.completed src e s c.original c.reads c.image typed
  let ⟨t,seen⟩ ← m.reopen
  let ⟨policy⟩ ← demand (policies t=policies s) "planned raw retained policy"
  have st := (TypedPlaced.support_of_policy s t policy true).trans sb
  let ⟨ws,cleans⟩ ← m.scrub t seen (same ▸ sb) st
  let final : Moved.Image src := ⟨s,m.base,emit m.clean ws,ws++m.combinedWords,c.original,by
    rw [m.clean_eq];simp only [emit,List.foldr_append]⟩
  let ⟨obs⟩ ← observe final raw
  let ⟨ends⟩ ← demand (∀ w ∈ ws, w.1.pos+w.2.size≤m.file.size-(src.size-(FileTrailer.split src e).body.size))
    "cleanup reaches retained suffix"
  have eof := TypedPlaced.cleanSuffix src m.clean e ws tail (by rw [m.fileActual] at ends;exact ends)
  return ⟨c,final,rfl,obs,c.stage.trans (actual src raw e s t _ m.clean final.clean cache arch valid
    c.original sb place seen st (same ▸ cleans) obs.actual eof)⟩
end OrdinaryImage
