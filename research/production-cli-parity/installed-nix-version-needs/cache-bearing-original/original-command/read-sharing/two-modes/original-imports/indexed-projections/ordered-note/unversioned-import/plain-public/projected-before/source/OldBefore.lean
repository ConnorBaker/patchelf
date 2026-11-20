import CountedProof
import CrossAcquire
import CacheModeOutput
open Patchelf Patchelf.CLI Patchelf.Elf ClassView StoredNeeded MappedPathSet
open Patchelf.Research Soname ResolutionCache.Phases
namespace BeforeComparison
def needRows (s : PathNameSource) :=
  s.worlds.map fun w => (w.1,w.2.map fun (r : PathNameRole) => r.rows.filter (fun row => row.1 == 0x6ffffffe))

def oldSourceBefore (a : Ready src e) (p : PathNameSource)
    (fresh : pathNameSource (emit src a.x.val) = .ok (some p)) :
    Except String {s // pathNameSource src = .ok (some s) ∧ s.meaning = p.meaning ∧ policies s = policies p} := do
  match CacheRoles.crossSource a with
  | .ok c =>
    return ⟨c.before,by
      obtain rfl := Option.some.inj (Except.ok.inj (fresh.symm.trans c.newRead))
      exact ⟨c.oldRead,c.meaning,c.policies⟩⟩
  | .error why =>
    let ⟨some s,read⟩ ← marked (pathNameSource src) | throw why
    let keys := needRows s
    let ⟨kept⟩ ← demand ((s.meaning == p.meaning) = true ∧ policies s = policies p ∧
      keys = needRows p ∧ keys.all (fun w => w.2.all Array.isEmpty) = true) why
    return ⟨s, read, beq_iff_eq.mp kept.1, kept.2.1⟩

end BeforeComparison
