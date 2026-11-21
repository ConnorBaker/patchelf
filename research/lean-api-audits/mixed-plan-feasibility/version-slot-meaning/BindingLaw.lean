import Patchelf.Elf.VersionReference
namespace Patchelf.Elf.VersionReference
open ClassView StoredNeeded
/-- The request, including its provider, hash and hidden bit from the auxiliary,
is sufficient for eligible imports, even at different masked slot numbers. -/
theorem equalImported
    (sa : request old pairs ia = some r) (sb : request fresh [] ib = some r)
    (oa : ordinary f syms ordinal ia allow = true)
    (ob : ordinary f syms ordinal ib allow = true) (nonzero : r.hash != 0) :
    binding f old pairs syms ordinal ia allow = binding f fresh [] syms ordinal ib allow := by
  rw [binding_imported _ _ _ _ _ _ _ _ sa oa nonzero,
      binding_imported _ _ _ _ _ _ _ _ sb ob nonzero]

theorem exactRaw (h : ordinary f syms ordinal raw allow = false) :
    binding f reqs pairs syms ordinal raw allow = .exact raw (request reqs pairs raw) := by
  unfold binding selectedBinding
  cases request reqs pairs raw <;> simp [h]
#print axioms equalImported
#print axioms exactRaw
end Patchelf.Elf.VersionReference
