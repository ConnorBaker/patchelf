import Patchelf.CLI.Flags
open Patchelf Elf ClassView MappedPathSet CLI
namespace DefinedPool

/-- Every registered dynamic view reaches the same declared version records and strings.
These are independently meaningful queries on the original file. -/
structure Roots (b : ByteArray) (s : PathNameSource) (a : DefinitionArea) (r : PathNameRole) : Prop where
  coords : ∃ table pool, versionDefinitionTagValue r.rows 0x6ffffffc=.ok table ∧
    versionDefinitionTagValue r.rows 5=.ok pool ∧ versionDefinitionTagValue r.rows 0x6ffffffd=.ok a.count ∧
    s.view.runtimeOrigin (some r.layers) b table a.table.len=.ok a.table ∧
    s.view.runtimeOrigin (some r.layers) b pool r.pool.size=.ok a.strings

private theorem forallYield (xs : List α) (step : α → PUnit → Except String (ForInStep PUnit))
    (ok : ∀ x ∈ xs, step x .unit=.ok (.yield .unit)) :
    forIn xs .unit step=.ok .unit := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons,ok x (by simp)]
    exact ih (fun y hy => ok y (by simp [hy]))

private theorem after {x : Except String PUnit} {k : PUnit → Except String α}
    (hx : x=.ok ()) (hk : k ()=.ok y) : (x >>= k)=.ok y := by rw [hx];exact hk
private theorem okBind (x : α) (f : α → Except String β) : (Except.ok x >>= f)=f x := rfl

theorem acquired (declared : s.view.definitionArea b=.ok a)
    (names : a.denote s.view.format b=.ok ds)
    (roots : ∀ w ∈ s.worlds, ∀ r ∈ w.2, Roots b s a r) :
    definedPoolReads b s=.ok (ds,a.table :: ds.names.toList.map (fun (i,n) => versionNameSpan a.strings i n)) := by
  simp only [definedPoolReads,declared,names,okBind]
  apply after
  rotate_left
  · rfl
  apply forallYield
  rintro ⟨page,rs⟩ hw
  apply after
  rotate_left
  · rfl
  apply forallYield
  intro r hr
  obtain ⟨t,p,ht,hp,hc,h₁,h₂⟩ := (roots _ hw r hr).coords
  have refl (z : Span) : (z == z) = true := by change (z.pos == z.pos && z.len == z.len) = true; simp
  simp [refl,ht,hp,hc,h₁,h₂,need,bind,Except.bind,pure,Except.pure]
end DefinedPool
