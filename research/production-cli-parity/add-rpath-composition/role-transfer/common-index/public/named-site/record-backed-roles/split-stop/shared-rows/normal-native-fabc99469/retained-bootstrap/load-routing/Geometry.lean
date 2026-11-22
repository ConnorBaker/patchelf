import Patchelf.Elf.BootstrapPrefix
import ScalarOnly

open Patchelf.Elf ClassView
namespace BootstrapPrefix

open Patchelf.Research.ClassWrites

private theorem assign (f : Format) (base : Nat) (fields : List Slot) (value : Slot → Nat)
    (buf : ByteArray) (fit : ∀ k ∈ fields, Fits f.program base buf.size k (value k)) :
    ∃ out, fields.foldlM (fun b k => f.put b f.program base k (value k)) buf = .ok out ∧
      ∀ k, f.field out f.program base k = if k ∈ fields then value k else f.field buf f.program base k := by
  induction fields generalizing buf with
  | nil => exact ⟨buf, rfl, by simp⟩
  | cons h tail ih =>
    obtain ⟨mid, wrote, size, read, _⟩ := scalar f buf f.program base h (value h) (fit _ (by simp))
    obtain ⟨out, done, readTail⟩ := ih mid (fun k hk => size ▸ fit k (List.mem_cons_of_mem _ hk))
    refine ⟨out, by simp [List.foldlM, wrote, done, bind, Except.bind], fun k => ?_⟩
    rw [readTail, read]
    by_cases a : k ∈ tail <;> by_cases b : k = h <;> simp [a,b]

private abbrev prefixRow (old : Slot → Nat) (start : Nat) :=
  prefixField old start (old .address - (old .offset - start)) (old .offset - start)

theorem prefix_pages (old : Slot → Nat) (start g : Nat) (opened : Bool)
    (noleft : old .offset - start ≤ old .address) (nonempty : 0 < old .fileSize)
    (filePage : start / g = old .offset / g)
    (addrPage : (old .address - (old .offset - start)) / g = old .address / g) :
    let row := prefixRow old start
    loadPages g row = loadPages g old ∧ activePages opened g row = activePages opened g old := by
  have fileEnd : old .address - (old .offset - start) + (old .fileSize + (old .offset - start)) =
      old .address + old .fileSize := by omega
  have memEnd : old .address - (old .offset - start) + (old .memorySize + (old .offset - start)) =
      old .address + old .memorySize := by omega
  have fileNonzero : old .fileSize + (old .offset - start) ≠ 0 := by omega
  have first : (old .fileSize + (old .offset - start) != 0) = true := bne_iff_ne.mpr fileNonzero
  have second : (old .fileSize != 0) = true := bne_iff_ne.mpr (Nat.ne_of_gt nonempty)
  have same : loadPages g (prefixRow old start) = loadPages g old := by
    simp [loadPages, prefixRow, prefixField, fileEnd, memEnd, addrPage, filePage, first, second, Nat.ne_of_gt nonempty]
  refine ⟨same, ?_⟩
  simp [activePages, same, prefixRow, prefixField, fileEnd, memEnd, first, second, Nat.ne_of_gt nonempty]

/-- The same page sizes remain eligible for the real phtWorlds congruence filter. -/
theorem prefix_congruence (old : Slot → Nat) (start g : Nat) (within : start ≤ old .offset)
    (noleft : old .offset - start ≤ old .address)
    (filePage : start / g = old .offset / g)
    (addrPage : (old .address - (old .offset - start)) / g = old .address / g) :
    (prefixRow old start .address % g = prefixRow old start .offset % g) ↔
      old .address % g = old .offset % g := by
  have fs := Nat.div_add_mod start g
  have va := Nat.div_add_mod (old .address - (old .offset - start)) g
  rw [filePage] at fs
  rw [addrPage] at va
  have := Nat.div_add_mod (old .offset) g
  have := Nat.div_add_mod (old .address) g
  simp only [prefixRow, prefixField]
  omega

/-- Write success and page interpretation from a source-bound nonempty row, scalar capacity
    in the current buffer, and the retained flag byte(s) before this stage. -/
theorem writeLoad_pages (buf : ByteArray) (f : Format) (base : Nat) (old : Slot → Nat)
    (start g : Nat) (opened : Bool) (noleft : old .offset - start ≤ old .address)
    (nonempty : 0 < old .fileSize) (filePage : start / g = old .offset / g)
    (addrPage : (old .address - (old .offset - start)) / g = old .address / g)
    (flag : f.field buf f.program base .flags = old .flags)
    (fit : ∀ k ∈ [Slot.offset,.address,.physicalAddress,.fileSize,.memorySize],
      Fits f.program base buf.size k (prefixRow old start k)) :
    ∃ out, writeLoad f base buf old start (old .address - (old .offset - start)) (old .offset - start) = .ok out ∧
      let row := f.field out f.program base
      loadPages g row = loadPages g old ∧ activePages opened g row = activePages opened g old := by
  obtain ⟨out, placed, read⟩ := assign f base _ _ buf fit
  refine ⟨out, placed, ?_⟩
  have law := prefix_pages old start g opened noleft nonempty filePage addrPage
  have same : loadPages g (f.field out f.program base) = loadPages g (prefixRow old start) := by
    simp [loadPages, read, prefixRow, prefixField, flag]
  exact ⟨same.trans law.1, Eq.trans (by simp [activePages, same, read, prefixRow, prefixField, flag]) law.2⟩

end BootstrapPrefix
