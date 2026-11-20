import OldFlags
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
namespace OriginalComparison

theorem selectedOutput (s : Source opts src text e) :
    s.slot.convert (if opts.forceRpath then 15 else 29) = .ok (StoredNeeded.emit src s.words) := by
  have eq := selectedConverter src text e s.v s.row s.st s.was s.poolIdx s.poolIndex s.stAt
    s.originalName s.selected (tag := ((if opts.forceRpath then DynTag.rpath else .runpath).encodeU64.toNat))
  have got : s.slot.convert ((if opts.forceRpath then DynTag.rpath else .runpath).encodeU64.toNat) =
      .ok (StoredNeeded.emit src s.words) := by
    rw [eq]; simp [s.schedule,DynamicRows.write_useful s.license,Bind.bind,Except.bind]
  cases h : opts.forceRpath <;> simpa only [h, ↓reduceIte,Bool.false_eq_true] using got

theorem framed (s : Source opts src text e)
    (one : (e.dynamic.getD #[]).filter (·.isRpathish) = #[s.row]) (fits : text.size ≤ s.slot.stop)
    (n : Nat) :
    let out := StoredNeeded.emit src s.words
    framedPathFile? src (out.extract 0 n) n e text opts.forceRpath = some out := by
  unfold framedPathFile?
  rw [s.validate,one]
  change (do let (_,some chosen) ← exclusiveSlotAt? src e s.v s.row none (some text) | none
             guard (text.size ≤ chosen.stop)
             let out ← (chosen.convert (if opts.forceRpath then 15 else 29)).toOption
             guard (out.extract 0 n == (StoredNeeded.emit src s.words).extract 0 n)
             return out) = _
  rw [s.selected]
  letI : LawfulBEq ByteArray := byteArrayLawfulBEq
  simp [fits,guard,selectedOutput s,Except.toOption]
#print axioms framed
end OriginalComparison
