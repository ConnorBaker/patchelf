import Patchelf.CLI.PathRows

namespace Patchelf.CLI.SharedRequestReview

theorem lastRow (xs : Array α) (p : α → Bool) :
    lastPathRow xs.zipIdx p =
      xs.toList.zipIdx.reverse.findSome? (fun (r,i) => if p r then some i else none) := by
  simp [lastPathRow, ← Array.findSome?_toList]

theorem selection (xs : Array α) (tag : α → Nat) (force : Bool) :
    pathOccurrences xs tag force =
      (let last := fun (t : Nat) => xs.toList.zipIdx.reverse.findSome?
          (fun (r,i) => if tag r == t then some i else none)
       let rp := last 15
       let run := last 29
       (run.orElse fun _ => rp).map fun i => (i, if !force && run.isSome then rp else none)) := by
  simp only [pathOccurrences,lastRow]

theorem secondary (other : Option Nat) (old raw : ByteArray) (shared : Unit → Except ε Bool) :
    secondaryPath other old raw shared =
      (match other with
      | none => .ok none
      | some j => if old == raw then .ok none else if old.size < raw.size then .ok (some j)
        else do return if ← shared () then some j else none) := by
  cases other with
  | none => rfl
  | some j =>
    by_cases same : old == raw <;> by_cases grows : old.size < raw.size <;>
      simp only [secondaryPath, Option.filterM, same, grows, ↓reduceIte, pure, Except.pure]
    all_goals try rfl
    all_goals cases shared () <;> rfl

open Patchelf.Elf

theorem encode_injective {a b : DynTag} (h : a.encodeU64.toNat = b.encodeU64.toNat) : a = b := by
  have e : a.encodeU64 = b.encodeU64 := UInt64.toNat_inj.mp h
  rw [← DynTag.decodeU64_encodeU64 a, ← DynTag.decodeU64_encodeU64 b, e]

theorem tagEq (a b : DynTag) : (a.encodeU64.toNat == b.encodeU64.toNat) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact ⟨encode_injective, fun h => h ▸ rfl⟩

theorem codedRow (rows : Array DynEntry) (tag : DynTag) :
    lastPathRow rows.zipIdx (fun r => r.tag.encodeU64.toNat == tag.encodeU64.toNat) =
      finalTagIndex rows tag := by
  simp only [tagEq,finalTagIndex]

end Patchelf.CLI.SharedRequestReview
