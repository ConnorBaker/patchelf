import Patchelf.Elf.BootstrapPrefix
open Patchelf Elf ClassView StoredNeeded BootstrapPrefix
namespace BootstrapPrefix
private theorem tail_ok (q : Except ε α) (k : α → Except ε β) (h : (q >>= k)=.ok b) :
    ∃ a, k a=.ok b := by cases q with
  | error _ => contradiction
  | ok a => exact ⟨a,h⟩

theorem Assignment.finish_output (p : BootstrapPrefix.Assignment) (src : ByteArray) (watched)
    (h : p.finish src watched=.ok b) : b=emit (padded src p.extra) p.words := by
  unfold Assignment.finish at h
  obtain ⟨_,h⟩ := tail_ok _ _ h
  obtain ⟨_,h⟩ := tail_ok _ _ h
  cases opt : p.expected <;> simp only [opt] at h
  all_goals
    repeat' obtain ⟨_,h⟩ := tail_ok _ _ h
    by_cases watch : (p.tail || !watched.isEmpty)=true
    · simp only [watch,if_true] at h
      repeat' obtain ⟨_,h⟩ := tail_ok _ _ h
      exact (Except.ok.inj h).symm.trans (List.foldr_append ..).symm
    · simp only [watch] at h
      exact (Except.ok.inj h).symm.trans (List.foldr_append ..).symm
end BootstrapPrefix
