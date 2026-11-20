import Patchelf.Elf.PathIndexAssignments
import Patchelf.Elf.ShrinkPath
namespace Patchelf.Elf.ClassView.PathIndex

/-- The old-preferred stored code resolves to each shared physical reader's own
requested source text, including cases where those texts differ. -/
theorem selected_meaning {pool : StringTable} {text : ByteArray} (h : choose sites fallback site goals = some index)
    (member : (pool,text) ∈ windows sites fallback site.field goals) :
    pool.lookup index = some text := by
  have ok := choose_sound h
  unfold fits windowAccepts at ok
  have each := Array.all_eq_true_iff_forall_mem.mp ok (pool,text) member
  simp only [StoredNeeded.Site.matchesWindows_eq, decide_eq_true_eq] at each
  simp only [StoredNeeded.Site.names, Option.bind_eq_bind] at each
  cases found : pool.lookup index <;> simp_all

end Patchelf.Elf.ClassView.PathIndex

namespace Patchelf.Elf.ClassView
/-- Source candidates and byte licenses compute the actual writer and give a
role-specific interpretation for every emitted index. -/
theorem role_indices_useful
    (h : PathIndex.Resources f src fallback sites allowed picked fixed frame goals) :
    let dst := StoredNeeded.emit src (PathIndex.words f picked ++ fixed)
    assignPathIndices f src fallback sites linked initial allowed fixed frame goals =
      .ok (some (dst,PathIndex.linkedIndex linked initial picked)) ∧
    ∀ site index, (site,index) ∈ picked →
      site.field.bytes dst = StoredNeeded.encode f site.field.len index ∧
      ∀ pair ∈ PathIndex.windows sites fallback site.field goals, pair.1.lookup index = some pair.2 := by
  refine ⟨assignPathIndices_useful h, ?_⟩
  intro site index member
  refine ⟨assignPathIndices_word h member, ?_⟩
  intro pair enrolled
  exact PathIndex.selected_meaning (PathIndex.choose_of_candidate (h.1.2 _ _ member).1) enrolled
end Patchelf.Elf.ClassView
#print axioms Patchelf.Elf.ClassView.role_indices_useful
