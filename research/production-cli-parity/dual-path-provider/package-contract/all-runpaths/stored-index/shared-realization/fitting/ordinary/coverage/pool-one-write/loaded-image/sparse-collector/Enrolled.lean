import Patchelf.Elf.MappedPathSet
import Std.Do.Triple.SpecLemmas
open Std.Do
open Patchelf Elf ClassView MappedPathSet
namespace Enrolled

def bounded (limit : Nat) (objects : List ObjectLocation) :=
  ∀ obj ∈ objects, obj.memory.pos+obj.memory.len ≤ limit

private def next : ForInStep σ → σ | .done a | .yield a => a

private theorem keep_list {α σ : Type} {out : σ} (xs : List α) (f : (x : α) → x ∈ xs → σ → Except String (ForInStep σ))
    (P : σ → Prop) (a : σ) (safe : P a)
    (step : ∀ x h b r, P b → f x h b = .ok r → P (next r))
    (ran : forIn' xs a f = .ok out) : P out := by
  let inv : PostCond σ (.except String .pure) := post⟨fun b => ⌜P b⌝, fun _ => ⌜True⌝⟩
  have total := Spec.forIn'_list_const_inv (xs := xs) (init := a) (f := f) (inv := inv) (by
    intro x hx b
    cases h : f x hx b with
    | error _ => exact fun _ => trivial
    | ok q => cases q <;> exact fun hb => step x hx b _ hb h)
  rw [ran] at total
  exact total safe

private theorem keep_range {σ : Type} {out : σ} (xs : Std.Legacy.Range)
    (f : (x : Nat) → x ∈ xs → σ → Except String (ForInStep σ))
    (P : σ → Prop) (a : σ) (safe : P a)
    (step : ∀ x h b r, P b → f x h b = .ok r → P (next r))
    (ran : forIn' xs a f = .ok out) : P out := by
  simp only [Std.Legacy.Range.forIn'_eq_forIn'_range'] at ran
  exact keep_list _ _ P a safe (fun x _ => step x _) ran

private theorem push {limit : Nat} {o : ObjectLocation} {os : List ObjectLocation}
    (ok : bounded limit os) (h : o.memory.pos+o.memory.len ≤ limit) :
    bounded limit (o::os) := by
  intro b mem
  rcases List.mem_cons.mp mem with eq | m
  · simpa [eq] using h
  · exact ok b m

theorem rowBounds {whole v src limit ro tab count symbol initial skip os}
    (beginning : bounded limit initial)
    (k : objectRowsAt whole v src limit ro tab count symbol initial skip = .ok os) : bounded limit os := by
  unfold objectRowsAt at k
  dsimp only at k
  simp only [bind_pure,pure_bind] at k
  change forIn' (m := Except String) [:count] initial _ = Except.ok os at k
  apply keep_range _ _ (bounded limit) initial beginning _ k
  intro j hj before result ok ran
  dsimp only at ran
  simp only [need] at ran
  have impossible (e : String) (f : Unit → Except String (ForInStep (List ObjectLocation))) : ((throw e : Except String Unit) >>= f) = Except.error e := rfl
  repeat' first
    | contradiction
    | solve | cases ran; exact ok
    | solve | cases ran; apply push ok; simp_all
    | (split at ran <;> try simp only [pure_bind,impossible] at ran)

private theorem nilBound (b : Nat) : bounded b [] := by simp [bounded]
private theorem extractBind {a : Except String α} {f : α → Except String β}
    (h : (a >>= f) = .ok out) : ∃ x, a = .ok x ∧ f x = .ok out := by
  cases a with
  | error _ => cases h
  | ok x => exact ⟨x,rfl,h⟩

theorem runtimeBounds {src source role os}
    (k : runtimeObjects src source role = .ok os) : bounded (256^source.view.format.word) os := by
  unfold runtimeObjects at k
  dsimp only at k
  split at k
  · cases k; exact nilBound _
  simp only [bind_pure,pure_bind] at k
  obtain ⟨a,_,k⟩ := extractBind (a := dynamicValue role.rows 6 _ _) k
  obtain ⟨b,_,k⟩ := extractBind (a := source.view.runtimeBytes (some role.layers) src a _) k
  change forIn' (m := Except String) ([:_] : Std.Legacy.Range) [] _ = Except.ok os at k
  apply keep_range _ _ _ [] (nilBound _) _ k
  intro j hj before result ok ran
  dsimp only at ran
  split at ran
  · cases ran; exact ok
  unfold need at ran
  split at ran
  · simp only [pure_bind] at ran
    cases ran; apply push ok; exact of_decide_eq_true ‹_ = true›
  · cases ran

theorem locationsBounds {whole v src limit ro skip os}
    (k : objectLocationsAt whole v src limit ro skip = .ok os) : bounded limit os := by
  unfold objectLocationsAt at k
  dsimp only at k
  simp only [bind_pure,pure_bind] at k
  change forIn v.sections.zipIdx [] _ = Except.ok os at k
  rw [← Array.forIn_toList] at k
  change forIn' (m := Except String) v.sections.zipIdx.toList [] _ = Except.ok os at k
  apply keep_list _ _ _ [] (nilBound _) _ k
  intro x hx before result ok ran
  rcases x with ⟨tab,i⟩
  dsimp only at ran
  split at ran
  · cases ran; exact ok
  obtain ⟨_,_,sub⟩ := extractBind (a := need _ _) ran
  obtain ⟨rows,rs,sub⟩ := extractBind (a := objectRowsAt _ _ _ _ _ _ _ _ _ _) sub
  cases sub
  exact rowBounds ok rs

theorem pathBounds {src source os} (k : pathObjects src source = .ok os) :
    bounded (256^source.view.format.word) os := by
  obtain ⟨all,acquired,rest⟩ := extractBind (a := objectLocationsAt _ _ _ _ _ _) k
  cases rest
  intro o mem
  exact locationsBounds acquired o (List.mem_filter.mp mem).1

theorem declaredBounds {v src os} (k : objectLocations v src = .ok os) :
    bounded (256^v.format.word) os := by
  unfold objectLocations objectLocationsWith at k
  have b := locationsBounds k
  have lim : 2^32 ≤ 256^v.format.word := by cases h : v.format.wide <;> simp [Format.word,h]
  exact fun o mem => Nat.le_trans (b o mem) lim
end Enrolled
