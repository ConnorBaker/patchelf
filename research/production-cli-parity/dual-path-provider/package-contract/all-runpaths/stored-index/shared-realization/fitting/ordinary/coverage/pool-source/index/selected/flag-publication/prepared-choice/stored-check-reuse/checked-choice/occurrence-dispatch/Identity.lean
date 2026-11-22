module
public import Cardinal
@[expose] public section
open Patchelf Patchelf.Elf ClassView MappedPathSet Patchelf.CLI.PathOccurrences
namespace OccurrenceOrder

private theorem sameRole {raw force} (r : PathNameRole)
    (eq : normalized r.strings = requested raw force r.strings) : many r = false := by
  by_cases hm : (paths r.strings).size > 1
  · have small := shortOfMany _ hm raw force
    rw [← eq,normSize] at small
    exact False.elim (Nat.lt_irrefl _ small)
  · simp [many,hm]

theorem identityDisagrees {s : PathNameSource} {raw force} (hm : multiple s = true) :
    normalize s.meaning ≠ setMeaning s.meaning raw force := by
  intro e
  have l : s.linked.toList.map (fun r => normalized r.strings) =
      s.linked.toList.map (fun r => requested raw force r.strings) := by
    simpa [normalize, mapStrings, setMeaning, requestMeaning, PathNameSource.meaning,
      normalized, requested, Function.comp_def] using congrArg (fun m => m.linked.toList) e
  have sl : s.linked.toList.any many = false := by
    exact List.any_eq_false.mpr (fun r hr => by rw [sameRole r (List.map_inj_left.mp l r hr)]; decide)
  have w : s.worlds.map (fun p => (p.1,p.2.map (fun r => normalized r.strings))) =
      s.worlds.map (fun p => (p.1,p.2.map (fun r => requested raw force r.strings))) := by
    simpa [normalize, mapStrings, setMeaning, requestMeaning, PathNameSource.meaning,
      normalized, requested, Function.comp_def] using congrArg PathNameMeaning.worlds e
  have sw : s.worlds.any (fun p => p.2.any many) = false := by
    apply List.any_eq_false.mpr
    intro p hp
    have inner : p.snd.any many = false := List.any_eq_false.mpr (fun r hr => by
      rw [sameRole r (List.map_inj_left.mp (congrArg Prod.snd (List.map_inj_left.mp w p hp)) r hr)]
      decide)
    rw [inner]
    decide
  simp [multiple, ← Array.any_toList, sl, sw] at hm

theorem identityDeclines {src raw : ByteArray} {s : PathNameSource} {force : Bool} (hm : multiple s = true) :
    (acceptElected src s s raw force src).isOk = false := by
  have no : (normalize s.meaning == setMeaning s.meaning raw force) = false := by
    cases h : (normalize s.meaning == setMeaning s.meaning raw force) with
    | false => rfl
    | true => exact False.elim (identityDisagrees hm (eq_of_beq h))
  cases h : hasRequestRole s raw <;>
    simp only [acceptElected, need, h, no, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind] <;> rfl
