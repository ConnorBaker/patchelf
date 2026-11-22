import SourceSuffix
import PolicySupport
import RestoredMove
import FramePublic
import ImageValidation
import Link
open Patchelf Elf Encoder ClassView StoredNeeded MappedPathSet PoolSource I386Image CLI
namespace TypedPlaced
private theorem finish (src raw : ByteArray) (o : Options) (e : ElfFile) (s t : PathNameSource) (mid out : ByteArray)
    (named : (e.findIdxByName ResolutionCache.sectionName.toUTF8).isNone=true)
    (cache : ((ResolutionCache.cacheOwner src e).toOption == some none)=true) (arch : (e.header.machine==183)=true)
    (valid : (validateImageSections src e).mapError (·.message)=.ok ()) (old : pathNameSource src=.ok (some s))
    (sb : supported s true=true) (place : placedPathPool o src e s raw=.ok mid) (seen : pathNameSource mid=.ok (some t))
    (st : supported t true=true) (scrub : cleanup src s mid (moved:=true)=.ok out)
    (checked : check src s raw true out=.ok out) (tail : keepsPathSuffix src e out=true)
    (verified : Moved.Requested.validation out=.ok out) :
    separateOrdinaryPool o src e raw=.ok out := by
  have run : moveOrdinaryPoolUsing src e raw (fun x => placedPathPool o src e x raw) true = .ok out := by
    unfold moveOrdinaryPoolUsing
    simp only [cache,arch,valid,old,sb,place,seen,st,scrub,checked,tail,need,Bool.true_or,Bool.true_and,if_true,bind,Except.bind,pure,Except.pure]
    exact verified
  simp only [separateOrdinaryPool,named,if_true,run];rfl

def qualify (src raw : ByteArray) (o : Options) (pe : ParsedElf) (s : PathNameSource)
    (old : pathNameSource src=.ok (some s)) : E {out //
    separateOrdinaryPool o src pe.elf raw=.ok out ∧ ImagePublic.Checked src raw out s} := do
  let e := pe.elf
  let ⟨named⟩ ← demand ((e.findIdxByName ResolutionCache.sectionName.toUTF8).isNone=true) "named cache needs independent transport"
  let ⟨cache⟩ ← demand ((ResolutionCache.cacheOwner src e).toOption == some none) "original cache"
  let ⟨arch⟩ ← demand (e.header.machine==183) "original machine"
  let ⟨(),valid⟩ ← getRead ((validateImageSections src e).mapError (·.message))
  let ⟨sb⟩ ← demand (supported s true=true) "unsupported original roles"
  let ⟨mid,same,suffix,place⟩ ← restored src raw o e s old
  let ⟨t,seen⟩ ← mid.reopen
  let ⟨policy⟩ ← demand ((policies t == policies s)=true) "original numeric policies changed by typed allocation"
  have st : supported t true=true := (support_of_policy s t (eq_of_beq policy) true).trans sb
  let ⟨zs,written⟩ ← mid.scrub t seen (same ▸ sb) st
  let final : Moved.Image src := ⟨s,mid.base,emit mid.clean zs,zs++mid.combinedWords,old,by
    rw [mid.clean_eq];simp only [emit,List.foldr_append]⟩
  let ⟨law⟩ ← ImagePublic.ready final raw
  let ⟨geometry⟩ ← ImageValidation.closed final
  let body := (FileTrailer.split src e).body.size
  let tail := src.size-body
  let ⟨ends⟩ ← demand (∀ w ∈ zs, w.1.pos+w.2.size≤mid.file.size-tail) "cleanup reaches original suffix"
  have clear : ∀ w ∈ zs, w.1.pos+w.2.size≤mid.clean.size-tail := by
    rw [mid.fileActual] at ends
    exact ends
  have eof := cleanSuffix src mid.clean e zs suffix clear
  have ck : check src s raw true final.clean=.ok final.clean := by obtain ⟨_,_,_,_,c,_⟩ := law;exact c
  return ⟨final.clean,finish src raw o e s t mid.clean final.clean named cache arch valid old sb place seen st
    (same ▸ written) ck eof geometry,law⟩
end TypedPlaced
