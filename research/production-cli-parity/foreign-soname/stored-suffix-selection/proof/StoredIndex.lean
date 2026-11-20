import Patchelf.Elf.ClassSoname
namespace Patchelf.Elf.ClassView

private theorem wholeLookup (p : StringTable) (t : ByteArray) (a i : Nat)
    (found : StringTable.findOffsetOf.loop p t a = some i) : p.lookup i = some t := by
  fun_induction StringTable.findOffsetOf.loop p t a with
  | case1 j bound read =>
    simp_all [StringTable.lookup]
  | case2 => grind
  | case3 => contradiction
  | case4 => contradiction

theorem storedIndex_prefers_whole {p : StringTable} {t i} (tag : Nat)
    (found : p.findOffsetOf t = some i) : storedStringIndex p t tag = some i := by
  simp [storedStringIndex,found]

theorem storedIndex_lookup {p : StringTable} {t tag i}
    (found : storedStringIndex p t tag = some i) : p.lookup i = some t := by
  cases h : p.findOffsetOf t with
  | some n =>
    rw [storedIndex_prefers_whole tag h] at found
    cases found
    exact wholeLookup p t 0 _ h
  | none =>
    simp [storedStringIndex,h] at found
    obtain ⟨_,eq⟩ := found
    cases hs : storedSuffix p t with
    | none => simp [hs] at eq
    | some j =>
      simp [hs] at eq
      subst i
      exact j.property

/-- The same first-NUL name satisfies the existing window observer at this index. -/
theorem storedIndex_site {p : StringTable} {t tag i} (s : Span)
    (found : storedStringIndex p t tag = some i) :
    (StoredNeeded.Site.mk false s p p).matchesWindows i (t,t) = true := by
  simp [StoredNeeded.Site.matchesWindows_eq,StoredNeeded.Site.names,storedIndex_lookup found]

#print axioms storedIndex_site
#print axioms storedIndex_prefers_whole
#print axioms storedIndex_lookup
end Patchelf.Elf.ClassView
