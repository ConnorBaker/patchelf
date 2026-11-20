import SurvivorReads
import OrderedRoots
import FinalVersions
open Patchelf.Elf Reader ClassView StoredNeeded CacheRoles
namespace Patchelf.Elf.ResolutionCache.Phases

theorem Ready.orderedRoots (a : Ready src e) (g : SectionOrigins a) (req : NeedSource e src a.g.sh a.n)
    (quiet : (a.old.sections[a.n]'(g.oldCount ▸ g.removed)).kind ≠ 0x6ffffffe) :
    roots a.v (fun j => Projection.field src a.x.val a.v.format a.v.format.sectionTable (a.v.shBase j) .info) =
      roots a.old (countAt a.old src) := by
  have sz : a.v.sections.size = a.old.sections.size-1 := g.newCount.trans (congrArg (· - 1) g.oldCount.symm)
  have hn : a.n < a.old.sections.size := g.oldCount ▸ g.removed
  have rows i (hi : i < a.old.sections.size) (other : i ≠ a.n) :=
    survivorReads a g req i (g.oldCount ▸ hi) other
  apply orderedIndexed _ _ _ _ a.n hn (by omega)
  · simp [rootAt,quiet]
  · intro j hj
    let i := if j < a.n then j else j+1
    have hi : i < a.old.sections.size := by dsimp [i]; split <;> omega
    have other : i ≠ a.n := by dsimp [i]; split <;> omega
    have rank : rankOf a.n i = j := by dsimp [i,rankOf]; split <;> simp_all <;> omega
    obtain ⟨same,need⟩ := rows i hi other
    simp only [rank] at same need
    have both := congrArg Prod.fst same
    have file := congrArg Prod.snd same
    change a.v.sections[j].kind = a.old.sections[i].kind at both
    change a.v.sections[j].file = a.old.sections[i].file at file
    change rootAt _ _ (a.v.sections[j],j) = rootAt _ _ (a.old.sections[i],i)
    by_cases hit : a.old.sections[i].kind = 0x6ffffffe
    · obtain ⟨link,keep,count⟩ := need hit
      have pool := poolAtRank a.old.sections a.v.sections a.n hn sz (fun k hk h => (rows k hk h).1)
        (a.old.sections[i].link) keep
      simp only [rootAt,both,hit,beq_self_eq_true,↓reduceIte,file,link,countAt,count]
      exact congrArg (fun l => some (NeedRoot.mk _ l _)) pool
    · simp [rootAt,both,hit]

/-- The original erased section can have any kind other than VERNEED. -/
theorem Ready.sectionPrefix (pe : ParsedElf) (a : Ready src pe.elf) (parsed : parse src = .ok pe)
    (held : Licensed src a.x.val [⟨40,8⟩]) (oldFmt : a.old.format = le64) (newFmt : a.v.format = le64)
    (req : NeedSource pe.elf src a.g.sh a.n)
    (quiet : ∀ hn : a.n < a.old.sections.size, a.old.sections[a.n].kind ≠ 0x6ffffffe)
    (s t : PathNameSource) (old : s.view = a.old) (new : t.view = a.v)
    (live : ∀ r ∈ roots a.old (countAt a.old src), LiveRoot src a.x.val a.old.format r) :
    ∃ ds, ∃ before : PathVersionNeeds.sections src s.view = .ok ds,
      ∃ after : PathVersionNeeds.sections (emit src a.x.val) t.view = .ok ds,
      CacheVersions.certifyWords src a.x.val a.valid s t = (do
        let cell ← VersionSupport.licensedCell src a.x.val
        CacheVersions.readings src (emit src a.x.val) s t ⟨ds,before,after⟩
          (CacheVersions.enrollRole src a.x.val s t cell)) := by
  have g := a.sectionOrigins pe parsed held oldFmt newFmt
  apply CacheVersions.certifyWords_source_prefix
  · simp [old,new,oldFmt,newFmt]
  · simpa [old,new] using a.orderedRoots g req (quiet _)
  · simpa [old] using live

end Patchelf.Elf.ResolutionCache.Phases
#print axioms Patchelf.Elf.ResolutionCache.Phases.Ready.sectionPrefix
