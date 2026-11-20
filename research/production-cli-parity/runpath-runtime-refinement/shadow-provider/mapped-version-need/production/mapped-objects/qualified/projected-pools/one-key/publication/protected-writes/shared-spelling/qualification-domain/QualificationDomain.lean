import DomainResources
import CoveredOne
import SelectedOne
namespace VersionWord.Joint
open Patchelf.Elf ClassView StoredNeeded MappedRequirements NeededReplacement CacheProtected
open Patchelf.Research.NeededPublic

theorem includes_original (admitted : (coveredOne src old text page).isOk = true) :
    (selectOne src old text).isOk = true := by
  cases h : coveredOne src old text page with
  | error e => simp [h,Except.isOk,Except.toBool] at admitted
  | ok complete =>
    unfold coveredOne at h
    obtain ⟨s,hs,h⟩ := getBind h
    obtain ⟨⟨obs,read⟩,ho,h⟩ := getBind h
    obtain ⟨⟨license⟩,hl,h⟩ := getBind h
    obtain ⟨⟨effect⟩,he,h⟩ := getBind h
    obtain ⟨⟨n,sourceNotes,targetNotes⟩,hn,h⟩ := getBind h
    obtain ⟨⟨⟨⟨⟩,ss⟩,sourceCache⟩,_,h⟩ := getBind h
    obtain ⟨⟨conditions⟩,hc,h⟩ := getBind h
    obtain ⟨p,hp,h⟩ := getBind h
    obtain ⟨armsProof,ha,_⟩ := getBind h
    have expected := license_of_arms ha
    have eq := Except.ok.inj (sourceCache.symm.trans p.noCache)
    have l : Licensed src s.words ss := by rw [show ss = p.cache from congrArg Prod.snd eq]; exact expected
    obtain ⟨⟨readSpans,⟨beforeCache,afterCache⟩⟩,cache⟩ := cache_evidence_of sourceCache l
    unfold selectOne
    simp only [hs,okBind,ho,hl,he,hn,cache,hc]
    rfl

end VersionWord.Joint
#print axioms VersionWord.Joint.includes_original
