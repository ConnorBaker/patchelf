import FramePublic
import CleanupWords
import ImageValidation
import CleanTrailer
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image CLI PackageRpath.Publication
namespace ImagePublic
attribute [local instance] byteArrayLawfulBEq
private def trailer (r : Moved.Image src) (e : ElfFile) : E (PLift
    ((r.clean.size == src.size && r.clean.extract (FileTrailer.split src e).body.size r.clean.size ==
      src.extract (FileTrailer.split src e).body.size src.size) = true)) := do
  let body := (FileTrailer.split src e).body.size
  let ⟨fit⟩ ← demand (body ≤ src.size) "original trailer offset"
  let ⟨clear⟩ ← demand (∀ w ∈ r.combinedWords, w.1.pos+w.2.size ≤ body) "assignment touches original trailer"
  let keep := Staged.unchanged src r.combinedWords ⟨body,src.size-body⟩ (by dsimp; omega)
    (fun w member => Or.inl (clear w member))
  have size : r.clean.size=src.size := by rw [r.clean_eq,emit_size]
  return ⟨by
    simp only [size,beq_self_eq_true,Bool.true_and]
    apply beq_iff_eq.mpr
    rw [r.clean_eq]
    simpa only [Span.bytes,show body+(src.size-body)=src.size by omega] using keep⟩

private theorem atCaller (pe : ParsedElf) (s t : PathNameSource) (src raw mid final : ByteArray)
    (cache : ((ResolutionCache.cacheOwner src pe.elf).toOption == some none)=true)
    (arch : (pe.elf.header.machine==183)=true)
    (valid : (validateImageSections src pe.elf).mapError (·.message)=.ok ())
    (old : pathNameSource src=.ok (some s)) (sb : supported s true = true)
    (place : terminalPool src s raw=.ok mid) (fresh : pathNameSource mid=.ok (some t))
    (st : supported t true=true) (clean : cleanup src s mid (moved:=true)=.ok final)
    (checked : check src s raw true final=.ok final)
    (tail : (final.size==src.size && final.extract (FileTrailer.split src pe.elf).body.size final.size ==
      src.extract (FileTrailer.split src pe.elf).body.size src.size)=true)
    (geometry : Moved.Requested.validation final=.ok final) :
    moveOrdinaryPoolUsing src pe.elf raw (fun r => terminalPool src r raw)=.ok final := by
  unfold moveOrdinaryPoolUsing
  simp only [cache,arch,valid,old,sb,place,fresh,st,clean,checked,tail,need,if_true,bind,Except.bind,pure,Except.pure]
  exact geometry

def terminal (src raw : ByteArray) : E {out // ∃ s pe, pathNameSource src=.ok (some s) ∧ parse src=.ok pe ∧
    moveOrdinaryPoolUsing src pe.elf raw (fun r => terminalPool src r raw)=.ok out ∧
    Checked src raw out s} := do
  let ⟨pe,par⟩ ← getRead ((parse src).mapError parseErrorMessage)
  let ⟨cache⟩ ← demand ((ResolutionCache.cacheOwner src pe.elf).toOption == some none) "original cache"
  let ⟨arch⟩ ← demand (pe.elf.header.machine==183) "original machine"
  let ⟨(),valid⟩ ← getRead ((validateImageSections src pe.elf).mapError (·.message))
  let ⟨some s,old⟩ ← getRead (pathNameSource src) | throw "missing original path roles"
  let ⟨sb⟩ ← demand (supported s true=true) "unsupported original roles"
  let ⟨ws,writes⟩ ← getRead (terminalAssignments src s raw)
  let ⟨lic⟩ ← demand (Licensed src ws []) "incompatible terminal assignments"
  let mid : Moved.Image src := ⟨s,emit src ws,ws,old,rfl⟩
  let ⟨os⟩ ← mid.owners
  have place : terminalPool src s raw=.ok mid.clean := by
    obtain ⟨o,a,b⟩ := os
    change ownedSectionSymbols (emit src ws)=.ok o at b
    change terminalPool src s raw = .ok (emit src ws)
    simp only [terminalPool,writes,bind,Except.bind,DynamicRows.write_useful lic,a,b,beq_self_eq_true,need,if_true,pure,Except.pure]
  let ⟨t,seen⟩ ← mid.reopen
  let ⟨st⟩ ← demand (supported t true=true) "unsupported predicted roles"
  let ⟨zs,scrub⟩ ← mid.scrub t seen sb st
  let final : Moved.Image src := ⟨s,emit mid.clean zs,zs++ws,old,by simp [mid,emit,List.foldr_append]⟩
  let ⟨law⟩ ← ready final raw
  let ⟨tail⟩ ← trailer final pe.elf
  let ⟨geometry⟩ ← ImageValidation.closed final
  have parsed : parse src=.ok pe := by
    cases k : parse src with
    | error => simp [Except.mapError,k] at par
    | ok q => exact congrArg Except.ok (Except.ok.inj ((show (.ok q : Except String ParsedElf) = _ from (by simpa [Except.mapError,k] using par))))
  have ch : check src s raw true final.clean=.ok final.clean := by obtain ⟨_,_,_,_,checked,_⟩ := law; exact checked
  return ⟨final.clean,s,pe,old,parsed,atCaller pe s t src raw mid.clean final.clean cache arch valid old sb place seen st scrub ch tail geometry,law⟩
end ImagePublic
