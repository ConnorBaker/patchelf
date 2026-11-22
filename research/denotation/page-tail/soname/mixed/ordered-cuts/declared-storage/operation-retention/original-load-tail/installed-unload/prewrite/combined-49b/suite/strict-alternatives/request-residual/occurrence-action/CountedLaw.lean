import Equivalent
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
namespace Patchelf.CLI.PathOccurrences

private theorem materialize (s target : PathNameSource) (raw : ByteArray) (xs : Array α)
    (f : α → Except String PathStrings) :
    countedAt s target raw xs f = countedAt s target raw (xs.map f) id := by
  simp [countedAt,Array.zip_map_left,Array.forIn_map]

private theorem saved {xs : Array α} {f : α → Except ε β} {ys : Array β}
    (h : xs.mapM f = .ok ys) : xs.map f = ys.map Except.ok := by
  rcases xs with ⟨xs⟩
  rcases ys with ⟨ys⟩
  simp at h ⊢
  induction xs generalizing ys with
  | nil => change Except.ok (ε:=ε) (#[] : Array β) = Except.ok ys.toArray at h; simp at h; simp [h]
  | cons x xs ih =>
    cases hx : f x <;> cases ht : xs.mapM f <;>
      simp [List.mapM_cons,hx,ht,bind,Except.bind,pure,Except.pure,Functor.map,Except.map] at h
    subst ys
    simp only [List.map_cons,hx,List.cons.injEq,true_and]
    exact ih _ (by rw [ht]; rfl)

theorem reuse {src : ByteArray} {s : PathNameSource} {raw : ByteArray} {force : Bool}
    (h : s.linked.mapM (fun r => roleEdit src s.view r true raw force) = .ok edits) (target : PathNameSource) :
    countedAt s target raw edits (fun f => pure (f raw)) = checkCounted src s target raw force := by
  unfold checkCounted
  rw [materialize s target raw edits,materialize s target raw s.linked]
  have eq := congrArg (Array.map (fun r : Except String (ByteArray → PathStrings) => (· raw) <$> r)) (saved h)
  congr 1
  simpa [Array.map_map, Function.comp_def,roleGoal,Functor.map,Except.map,bind,Except.bind,pure,Except.pure] using eq.symm

theorem issued_counted {b : ByteArray} {s : PathNameSource} {raw : ByteArray} {force : Bool}
    (h : issue b s raw force = .ok (m,k)) (t : PathNameSource) : k t = checkCounted b s t raw force := by
  unfold issue at h
  split at h
  · cases h; rfl
  · generalize ha : s.linked.mapM (fun r => roleEdit b s.view r true raw force) = a at h
    cases a with
    | error _ => contradiction
    | ok es =>
      generalize s.worlds.mapM (m:=Except String) (fun (page,rs) => do return (page,← rs.mapM (fun r => roleGoal b s.view r false raw force))) = w at h
      cases w with
      | error _ => contradiction
      | ok _ =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        apply reuse
        assumption
