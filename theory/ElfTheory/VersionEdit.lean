import ElfTheory.NeededPool
import ElfTheory.VersionOwners

namespace ElfTheory.VersionEdit
open Editor.Header VersionOwners

/-- One substitution applies to both the dependency declarations and provider owners. -/
def edit? (src : ByteArray) (sub : ByteArray → ByteArray) (writable : Area) (keep : List Nat := []) := do
  let l ← route src
  NeededPool.realize? src l (slots l) sub writable keep

def replace? (src old newName : ByteArray) (writable : Area) (keep : List Nat := []) :=
  edit? src (fun name => if name = old then newName else name) writable keep

private theorem groups {src out : ByteArray} {l : Layout} {sub : ByteArray → ByteArray}
    (h : ∀ p ∈ slots l, ∃ x, NeededPool.readName src l.pool p = some x ∧
      NeededPool.readName out l.pool p = some (sub x)) :
    ∃ ns vs, namesAt src l = some (ns,vs) ∧ namesAt out l = some (ns.map sub,vs.map sub) := by
  let get := fun b w (i : Nat) => NeededPool.readName b l.pool (i,w)
  have dep (i) (mem : i ∈ l.slots) := h (i,8) (by simp [slots,mem])
  have ver (i) (mem : i ∈ l.owners) := h (i,4) (by simp [slots,mem])
  obtain ⟨ns,a,b⟩ := NeededPool.mappedNames (old := get src 8) (new := get out 8) dep
  obtain ⟨vs,c,d⟩ := NeededPool.mappedNames (old := get src 4) (new := get out 4) ver
  refine ⟨ns,vs,?_,?_⟩
  · change (do return (← l.slots.mapM (get src 8), ← l.owners.mapM (get src 4))) = _
    simp [a,c]
  · change (do return (← l.slots.mapM (get out 8), ← l.owners.mapM (get out 4))) = _
    simp [b,d]

/-- Fresh observations on the emitted file recover the substitution on both ordered
    groups. The hypotheses concern only the original and its available resources. -/
theorem realizes (src : ByteArray) (elected : route src = some l)
    (source : NeededPool.Source src l (slots l) sub w keep) :
    ∃ out ns vs, edit? src sub w keep = some out ∧ out.size = src.size ∧
      (∀ i ∈ keep, out[i]? = src[i]?) ∧ names src = some (ns,vs) ∧
      names out = some (ns.map sub,vs.map sub) := by
  obtain ⟨out,built,size,frame,retained,mapped⟩ :=
    NeededPool.from_layout src source (pool_in_bounds elected) (slots_in_bounds elected)
  obtain ⟨ns,vs,before,after⟩ := groups mapped
  exact ⟨out,ns,vs,by simpa [edit?,elected] using built,size,retained,
    by simpa [names,elected] using before,
    by simpa [names,route_stable elected size frame] using after⟩

end ElfTheory.VersionEdit
