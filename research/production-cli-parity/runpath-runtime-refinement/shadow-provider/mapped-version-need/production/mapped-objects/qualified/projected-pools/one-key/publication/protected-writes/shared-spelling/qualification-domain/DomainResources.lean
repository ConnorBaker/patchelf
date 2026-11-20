import CacheNominal
import ForeignCache
import PrioritySelection
namespace VersionWord.Joint
open Patchelf.Elf ClassView StoredNeeded MappedRequirements NeededReplacement CacheProtected
open Patchelf.Research.NeededPublic

theorem license_of_arms {p : Profile src} {role : Source} {pairs : List Names} {spelling : Words} {cert : PLift (Arms p role pairs spelling)}
    (ran : arms p role pairs spelling = .ok cert) : Licensed src spelling p.cache := by
  unfold arms at ran
  obtain ⟨⟨ws,sel⟩,_,tail⟩ := getBind ran
  obtain ⟨⟨initial⟩,_,_⟩ := getBind tail
  exact ⟨initial.2.1.1,fun r hr => initial.2.1.2 r (List.mem_append_left _ hr)⟩

attribute [local irreducible] StoredNeeded.Licensed StoredNeeded.noRuntimeCache StoredNeeded.emit

private theorem recorded {r : Except String α} (h : r = .ok x) :
    NeededRoleRows.record r = .ok ⟨x,h⟩ := by cases h; rfl

theorem cache_evidence_of (read : (noRuntimeCache src.size).run src = .ok ((),ss))
    (lic : Licensed src ws ss) : ∃ cert,  cacheEvidence src ws = .ok cert := by
  unfold cacheEvidence
  conv => enter [1, cert, 1, 1]; change NeededRoleRows.record ((noRuntimeCache src.size).run src)
  rw [recorded read]
  rw [okBind]
  simp [lic,pure,Except.pure]
end VersionWord.Joint
