import ElfTheory.NeededRead
import ElfTheory.DynamicRows

namespace ElfTheory.Removal
open Editor.Dynamic

def key (rs : List WordRow) := rs.filter fun r => r.1 == 5 || r.1 == 10

def roleNames (tag : Nat) (tables : List ByteArray) (rs : List WordRow) :=
  tables.mapM fun t => (NeededRead.values rs tag).mapM (Indirect.spelling t)

abbrev names := roleNames 1

private def vote (unwanted : List ByteArray) (index : Nat) (table : ByteArray) : Option Bool := do
  return !unwanted.contains (← Indirect.spelling table index)

def keep (tables unwanted : List ByteArray) (r : WordRow) : Option Bool := do
  if r.1 != 1 then return true
  let t :: ts := tables | none
  let b ← vote unwanted r.2 t
  if ts.all (fun p => vote unwanted r.2 p == some b) then return b else none

abbrev filteredLines (ns : List (List ByteArray)) (unwanted : List ByteArray) :=
  ns.map (·.filter fun s => !unwanted.contains s)

private theorem agreed {ts us : List ByteArray} (member : t ∈ ts)
    (ok : (keep ts us (1,i)).isSome) : keep ts us (1,i) = vote us i t := by
  cases ts with
  | nil => simp at member
  | cons head tail =>
    cases h : vote us i head with
    | none => simp [keep,h] at ok
    | some b =>
      by_cases all : tail.all (fun p => vote us i p == some b)
      · simp only [List.mem_cons] at member
        rcases member with rfl | m
        · simp [-List.all_eq_true,keep,h,all]
        · simp [-List.all_eq_true,keep,h,all,beq_iff_eq.mp (List.all_eq_true.mp all t m)]
      · simp [-List.all_eq_true,keep,h,all] at ok

private theorem key_filter (ts us : List ByteArray) (rs : List WordRow) :
    key (rs.filter fun r => keep ts us r == some true) = key rs := by
  unfold key
  rw [List.filter_filter]
  congr 1
  funext r
  by_cases h : r.1 = 1
  · simp [h]
  · simp [keep,h]

private theorem mapM_cons_some {f : α → Option β} {x xs ys}
    (h : (x :: xs).mapM f = some ys) : ∃ y, f x = some y ∧ ∃ zs, xs.mapM f = some zs ∧ y::zs = ys := by
  simpa only [List.mapM_cons,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] using h

theorem mapM_image {f : α → Option β} {g : α → Option γ} {op : β → γ} {xs : List α} {ys : List β}
    (source : xs.mapM f = some ys) (point : ∀ x ∈ xs, ∀ y, f x = some y → g x = some (op y)) :
    xs.mapM g = some (ys.map op) := by
  induction xs generalizing ys with
  | nil => simp at source; subst ys; rfl
  | cons x xs ih =>
    obtain ⟨y,read,zs,rest,rfl⟩ := mapM_cons_some source
    simp [point x (by simp) y read,ih rest (fun a m => point a (by simp [m]))]

private theorem one_table (tables unwanted : List ByteArray) (member : t ∈ tables) (rs : List WordRow)
    (ok : ∀ r ∈ rs, (keep tables unwanted r).isSome)
    (old : (NeededRead.values rs 1).mapM (Indirect.spelling t) = some ns) :
    (NeededRead.values (rs.filter fun r => keep tables unwanted r == some true) 1).mapM (Indirect.spelling t) =
      some (ns.filter fun n => !unwanted.contains n) := by
  induction rs generalizing ns with
  | nil => simp [NeededRead.values] at old; subst ns; rfl
  | cons r rs ih =>
    obtain ⟨tag,i⟩ := r
    by_cases isNeed : tag = 1
    · subst tag
      have voteEq := agreed (us := unwanted) member (ok (1,i) (by simp))
      obtain ⟨n,read,rest,tail,rfl⟩ := mapM_cons_some (x := i) (xs := NeededRead.values rs 1)
        (f := Indirect.spelling t) (by simpa [NeededRead.values] using old)
      have recurse := ih (fun _ m => ok _ (by simp [m])) tail
      simp [vote,read] at voteEq
      simp [NeededRead.values] at recurse
      by_cases remove : n ∈ unwanted <;> simp [remove,voteEq,NeededRead.values,read,recurse]
    · have recurse := ih (fun _ m => ok _ (by simp [m])) (ns := ns)
      have keepIt : keep tables unwanted (tag,i) = some true := by simp [keep,isNeed]
      simpa [NeededRead.values,List.filter_cons,List.filterMap_cons,keepIt,isNeed] using recurse (by simpa [NeededRead.values,List.filterMap_cons,isNeed] using old)

/-- Successful votes move filtering through every participating bounded name reader. -/
theorem filtered_names {ts us : List ByteArray} {rs : List WordRow}
    (total : ∀ r ∈ rs, (keep ts us r).isSome) (old : names ts rs = some ns) :
    key (rs.filter fun r => keep ts us r == some true) = key rs ∧
    names ts (rs.filter fun r => keep ts us r == some true) = some (filteredLines ns us) := by
  exact ⟨key_filter ..,mapM_image old (fun t m _ => one_table ts us m rs total)⟩

/-- The value carried by the terminating DT_NULL may change without changing either projection. -/
theorem selected_names {f : Editor.Header.Format} {before after : List WordRow} {src dst : ByteArray}
    {ts us : List ByteArray} {ns : List (List ByteArray)}
    (start : DynamicRows.scan f src = .ok before) (finish : DynamicRows.scan f dst = .ok after)
    (old : names ts before = some ns) (total : DynamicRows.accepts before (keep ts us) = true)
    (filtered : after.dropLast = before.dropLast.filter (fun r => keep ts us r == some true)) :
    key after = key before ∧ names ts after = some (filteredLines ns us) := by
  obtain ⟨xs,term,rfl,_⟩ := scanned start
  obtain ⟨ys,stop,rfl,_⟩ := scanned finish
  simp only [List.dropLast_concat] at filtered
  subst ys
  simp only [DynamicRows.accepts,List.dropLast_concat,List.all_eq_true] at total
  have meaning := filtered_names total (ns := ns) (by simpa [names,roleNames,NeededRead.values] using old)
  simpa [key,names,roleNames,NeededRead.values] using meaning

end ElfTheory.Removal
