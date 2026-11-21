import DependencySchedule
import FilteredNames
open Patchelf Elf CLI ClassView OrderedAdd StoredNeeded I386Image CompiledDependencies
namespace BalancedSource
set_option linter.unusedSimpArgs false
local instance : DecidableEq LoadPages := fun a b => by cases a; cases b; simp only [LoadPages.mk.injEq]; infer_instance

def swap : List α → List α
  | a::b::xs => b::a::xs
  | xs => xs

theorem swapMap (f : α → β) (xs : List α) : (swap xs).map f=swap (xs.map f) := by
  cases xs with
  | nil => rfl
  | cons a xs => cases xs <;> rfl

theorem swapM (f : α → Except String β) (xs : List α) (h : xs.mapM f=.ok ys) :
    (swap xs).mapM f=.ok (swap ys) := by
  cases xs with
  | nil => cases h; rfl
  | cons a xs =>
    cases xs with
    | nil => cases u : f a <;> simp [swap,List.mapM_cons,u,bind,Except.bind,pure,Except.pure] at h ⊢; cases h; rfl
    | cons b bs =>
      cases u : f a <;> cases v : f b <;> cases t : bs.mapM f <;>
        simp [swap,List.mapM_cons,u,v,t,bind,Except.bind,pure,Except.pure] at h ⊢
      cases h; rfl

def mappedSwap (src : ByteArray) (ls : List LoadPages) (old fresh : Array Row)
    (a b : List (Nat × ByteArray)) (before : mappedNames src ls old=.ok a)
    (after : mappedNames src ls fresh=.ok b) : Except String (PLift (b=swap a)) := do
  let ⟨base⟩ ← demand (addressOf fresh=addressOf old) "changed original pool pointer"
  let ⟨keys⟩ ← demand (offsetsOf fresh=swap (offsetsOf old)) "distinct dependency slot indexing"
  return ⟨by
    change ((offsetsOf old).mapM fun i => do return (i,← mappedName src ls (addressOf old+i)))=.ok a at before
    change ((offsetsOf fresh).mapM fun i => do return (i,← mappedName src ls (addressOf fresh+i)))=.ok b at after
    rw [base,keys] at after
    exact Except.ok.inj (after.symm.trans (swapM _ _ before))⟩

open CacheRemoval
private theorem strings_rows (pool : ByteArray) (rs : Array Key) (tags : Nat → Bool) :
    refStrings pool rs tags = List.toArray <$> (enrolled rs tags).mapM (readRef pool) := by
  rcases rs with ⟨xs⟩
  unfold refStrings readRefs enrolled
  rw [List.filterMapM_toArray]
  dsimp only
  congr 1
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : tags x.1 <;> simp [hx,ih]

def linkedSwap (raw : ByteArray) (old fresh : Array Row) (tags : Nat → Bool)
    (xs ys : StringRefs) (before : refStrings raw old tags=.ok xs)
    (after : refStrings raw fresh tags=.ok ys) : Except String (PLift (ys.toList=swap xs.toList)) := do
  let ⟨keys⟩ ← demand (enrolled fresh tags=swap (enrolled old tags)) "linked source row indexing"
  return ⟨by
    rw [strings_rows] at before after
    cases hh : (enrolled old tags).mapM (readRef raw) with
    | error e => rw [hh] at before; contradiction
    | ok vs =>
      rw [hh] at before; cases before
      rw [keys,swapM _ _ hh] at after; cases after
      simp⟩

def switched (rs : Array Row) : Array Row := Id.run do
  let (a::b::_) := (rs.toList.filter (·.1 == 1)).map Prod.snd | return rs
  let mut n := 0
  let mut out := #[]
  for r in rs do
    if r.1==1 then
      out := out.push (1,if n==0 then b else if n==1 then a else r.2)
      n := n+1
    else out := out.push r
  return out
end BalancedSource
