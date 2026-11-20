import TraceCapture
open Patchelf.Elf Patchelf.Elf.ClassView
namespace FixedOrigin.GrowingNames.SymbolTrace
def Acquired (b : ByteArray) (v : View) (r : PathNameRole) : Prop :=
  (r.rows.any (·.1 == 6) = false ∧ r.uses = #[]) ∨
    ∃ c, v.runtimeNameCounts64 b r.layers r.rows = .ok c ∧ r.uses = c.uses

def observedUse (o : Observation b s) (i : Nat) (hi : i < s.worlds.length)
    (j : Nat) (hj : j < s.worlds[i].2.length) : E (PLift (Acquired b s.view s.worlds[i].2[j])) := by
  rcases o with ⟨f,v,p,d,h,counts⟩
  subst s
  have wi : i < d.worlds.length := by simpa [Source.value] using hi
  have ri : j < d.worlds[i].2.length := by simpa [Source.value] using hj
  let a := d.worlds[i].2[j]
  have result : E (PLift (Acquired b v a.value)) := by
    cases hc : a.useCount with
    | none =>
      if ht : a.rows.any (·.1 == 6) = false then
        exact .ok ⟨Or.inl ⟨ht,by simp [Role.value,hc]⟩⟩
      else exact .error "missing symbol count witness"
    | some c =>
      exact .ok ⟨Or.inr ⟨c.val,counts _ _ c.val c.property,by simp [Role.value,hc]⟩⟩
  simpa only [Source.value,List.getElem_map] using result
end FixedOrigin.GrowingNames.SymbolTrace
#print axioms FixedOrigin.GrowingNames.SymbolTrace.observedUse
