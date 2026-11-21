import Patchelf.CLI.PathRows
import Patchelf.CLI.PathOccurrences

open Patchelf.Elf ClassView
namespace Patchelf.CLI.OccurrenceComparison

private theorem map_find (xs : List α) (p : α → Bool) (v : α → β) :
    (xs.find? p).map v = xs.findSome? (fun x => if p x then some (v x) else none) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [List.find?, List.findSome?, h, ih]

private theorem indexed (xs : Array α) (p : α → Bool) :
    (xs.zipIdx.findRev? (fun q => p q.1)).map Prod.snd =
      xs.toList.zipIdx.reverse.findSome? (fun (r,i) => if p r then some i else none) := by
  simp only [Array.findRev?_eq_find?_reverse, ← Array.find?_toList, Array.toList_reverse,
    Array.toList_zipIdx, map_find]

theorem selected (xs : Array α) (tag : α → Nat) (force : Bool) :
    ShrinkPath.occurrences xs.zipIdx (fun q => tag q.1) Prod.snd (!force) =
      (let last := fun (k : Nat) => xs.toList.zipIdx.reverse.findSome?
          (fun (r,i) => if tag r == k then some i else none)
       let run := last 29
       let rp := last 15
       (run.orElse (fun _ => rp), if !force && run.isSome then rp else none)) := by
  unfold ShrinkPath.occurrences
  dsimp only
  rw [indexed xs (fun x => tag x == 29), indexed xs (fun x => tag x == 15)]
  split <;> rename_i h <;> cases force <;> simp_all only [Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and, Option.isSome_none, Option.isSome_some, Option.orElse_some, Option.orElse_none, ↓reduceIte, Bool.false_eq_true]

private theorem back (xs : Array α) (p : α → Bool) :
    xs.findRev? p = (xs.filter p).back? := by
  cases xs with
  | mk xs => simp
open PathOccurrences

def originalRoleGoal (src : ByteArray) (v : View) (r : PathNameRole) (linked : Bool)
    (raw : ByteArray) (force : Bool) (written : ByteArray := InterpSection.visible raw) : Except String PathStrings := do
  let path := written
  let tag := if force then 15 else 29
  let refs := r.strings
  let run := refs.toList.zipIdx.reverse.findSome? fun ((k,_),i) => if k == 29 then some i else none
  let rp := refs.toList.zipIdx.reverse.findSome? fun ((k,_),i) => if k == 15 then some i else none
  let some i := run.orElse (fun _ => rp) | return if raw.isEmpty then refs else refs.push (tag,some path)
  let some (_,some old) := refs[i]? | throw "invalid selected path occurrence"
  let converted := refs.set! i (tag,some path)
  if old == raw then return converted
  if !force && run.isSome then
    if let some other := rp then
      let some (_,index) := (r.rows.filter (fun row => pathStringTag row.1))[i]?
        | throw "missing selected path index"
      if raw.size > old.size || (← shared src v r linked (index+old.size)) then
        return converted.set! other (15,some path)
  return converted

theorem goal_exact (src : ByteArray) (v : View) (r : PathNameRole) (linked : Bool)
    (raw : ByteArray) (force : Bool) (written : ByteArray) :
    roleGoal src v r linked raw force written = originalRoleGoal src v r linked raw force written := by
  unfold roleGoal originalRoleGoal
  dsimp only
  rw [selected r.strings Prod.fst force]
  dsimp only
  have runExists : ∃ x, (r.strings.toList.zipIdx.reverse.findSome? (fun ((k,_),i) => if k == 29 then some i else none)) = x := ⟨_,rfl⟩
  have rpExists : ∃ x, (r.strings.toList.zipIdx.reverse.findSome? (fun ((k,_),i) => if k == 15 then some i else none)) = x := ⟨_,rfl⟩
  obtain ⟨run,hrun⟩ := runExists
  obtain ⟨rp,hrp⟩ := rpExists
  cases run <;> cases rp <;> cases force <;> simp only [hrun,hrp, Option.orElse_none,Option.orElse_some,Option.isSome_none,
      Option.isSome_some,Bool.not_true,Bool.not_false,Bool.false_and,Bool.true_and,↓reduceIte,Bool.false_eq_true]
  all_goals repeat' first | rfl | contradiction | simp_all (config := {failIfUnchanged := true}) | split
  rename_i index _
  generalize shared src v r linked (index + _) = answer
  cases answer with
  | error => rfl
  | ok value => simp only [Except.bind, bind, Except.map, Functor.map, pure, Except.pure]; split <;> rfl

open ShrinkPath

def originalSelectRole [Monad m] (probe : ByteArray → m Bool) (prefixes : List ByteArray)
    (rows : Array (Nat × ByteArray)) : m (Option ByteArray) := do
  let last := fun tag => (rows.filter (fun (k,_) => k == tag)).back?.map Prod.snd
  let some old := (last 29).orElse (fun _ => last 15) | return none
  let names := rows.toList.filterMap fun (k,s) => if k == 1 then some s else none
  return some (← select probe (components old) prefixes names)


theorem lastText (rows : Array (Nat × ByteArray)) :
    (occurrences rows Prod.fst Prod.snd).1 =
      (let last := fun k => (rows.filter (fun (t,_) => t == k)).back?.map Prod.snd
       (last 29).orElse (fun _ => last 15)) := by
  unfold occurrences
  dsimp only
  rw [back,back]
  split <;> rename_i h <;> simp only [h,Option.orElse_some,Option.orElse_none]

theorem shrink_exact [Monad m] (probe : ByteArray → m Bool) (prefixes : List ByteArray)
    (rows : Array (Nat × ByteArray)) :
    selectRole probe prefixes rows = originalSelectRole probe prefixes rows := by
  unfold selectRole originalSelectRole
  rw [lastText]
  rfl

private theorem tagEq (a b : DynTag) : (a.encodeU64.toNat == b.encodeU64.toNat) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h
    rw [← DynTag.decodeU64_encodeU64 a, ← DynTag.decodeU64_encodeU64 b, UInt64.toNat_inj.mp h]
  · rintro rfl
    rfl

theorem writer_selection (rows : Array DynEntry) (force : Bool) :
    occurrences rows.zipIdx (fun r => r.1.tag.encodeU64.toNat) Prod.snd (!force) =
    (let run := finalTagIndex rows .runpath
     let rp := finalTagIndex rows .rpath
     (run.orElse (fun _ => rp), if !force && run.isSome then rp else none)) := by
  rw [selected rows (fun r => r.tag.encodeU64.toNat) force]
  change (_,_) = (_,_)
  simp only [show (29 : Nat) = DynTag.runpath.encodeU64.toNat from rfl,
    show (15 : Nat) = DynTag.rpath.encodeU64.toNat from rfl, tagEq, finalTagIndex]

theorem secondary_exact (other : Option Nat) (old raw : ByteArray)
    (shared : Except ε Bool) (n : Nat) :
    (do let kept ← other.filterM (fun _ => if old.size < raw.size then pure true else shared)
        return kept == some n) =
    (do let replace ← if other.isSome && raw.size ≤ old.size then shared else pure (decide (raw.size > old.size))
        return replace && other == some n) := by
  by_cases h : old.size < raw.size
  · have h' := Nat.not_le.mpr h
    cases other <;> simp [h,h',Option.filterM]
  · have h' := Nat.not_lt.mp h
    cases other <;> cases shared with
    | error e => simp [h,h',Option.filterM, bind,Except.bind, pure, Except.pure, Functor.map,Except.map]
    | ok value => cases value <;> simp [h,h',Option.filterM, bind,Except.bind, pure, Except.pure, Functor.map,Except.map]

#print axioms goal_exact
#print axioms shrink_exact
#print axioms writer_selection
#print axioms secondary_exact
end Patchelf.CLI.OccurrenceComparison
