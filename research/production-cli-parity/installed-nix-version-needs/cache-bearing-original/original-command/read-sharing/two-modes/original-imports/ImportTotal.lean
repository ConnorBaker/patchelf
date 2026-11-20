import Patchelf.Elf.PathVersionNeeds
open Patchelf.Elf ClassView PathVersionNeeds
namespace CacheVersions

abbrev Succeeds (action : Except String α) := ∃ a, action = .ok a

private theorem bind_ok {x : Except String α} {f : α → Except String β}
    (h : Succeeds x) (k : ∀ a, Succeeds (f a)) : Succeeds (x >>= f) := by
  obtain ⟨a,rfl⟩ := h
  exact k a

private theorem loop_ok (xs : List α) (s : σ) (step : α → σ → Except String (ForInStep σ))
    (total : ∀ a b, Succeeds (step a b)) : Succeeds (forIn xs s step) := by
  induction xs generalizing s with
  | nil => exact ⟨_,rfl⟩
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply bind_ok (total x s)
    intro act
    cases act with
    | done => exact ⟨_,rfl⟩
    | yield next => exact ih next

theorem collect_ok (uses : Array Use)
    (read : {u // u ∈ uses} → Except String (Option Nat × Import))
    (cells : ∀ u, Succeeds (read u))
    (defs : Unit → Except String (List Nat)) (empty : defs () = .ok []) :
    Succeeds (collect uses read defs) := by
  unfold collect
  apply bind_ok
  · rw [← Array.forIn_toList]
    apply loop_ok
    intro u acc
    dsimp only
    split
    · rename_i prev _
      cases prev with | mk option info => cases option <;> exact ⟨_,rfl⟩
    · obtain ⟨⟨option,info⟩,h⟩ := cells u
      rw [h]
      cases option <;> exact ⟨_,rfl⟩
  · intro acc
    dsimp only
    split
    · simp [empty,need,bind,Except.bind,pure,Except.pure,Succeeds]
    · exact ⟨_,rfl⟩

end CacheVersions

namespace CacheVersions

abbrev selectedNames (r : PathNameRole) :=
  r.symbols.foldl (fun acc ns => if acc.size < ns.size then ns else acc) #[]

private theorem import_ok (f : Format) (names : Array (Option ByteArray)) (slots : SlotMap)
    (i : Nat) (data : ByteArray) (version : Unit → Except String ByteArray)
    (name : ∃ n, names[i]? = some (some n)) (cell : Succeeds (version ())) :
    Succeeds (imported f names slots i data version) := by
  obtain ⟨n,hit⟩ := name
  obtain ⟨b,read⟩ := cell
  unfold imported
  simp only [hit,read,bind,Except.bind]
  split <;> exact ⟨_,rfl⟩

theorem imports_ok (src : ByteArray) (v : View) (r : PathNameRole) (d : List Demand)
    (sym ver : Nat)
    (hs : dynamicValue (roots r) 6 "ambiguous import coordinate" "missing import coordinate" = .ok sym)
    (hv : dynamicValue (roots r) 0x6ffffff0 "ambiguous import coordinate" "missing import coordinate" = .ok ver)
    (nod : localIndices src v r = .ok [])
    (cells : ∀ u ∈ r.uses, (∃ n, (selectedNames r)[u.2.2]? = some (some n)) ∧
      Succeeds (v.runtimeBytes (some r.layers) src (sym+u.2.2*v.format.symbol.size) v.format.symbol.size) ∧
      Succeeds (v.runtimeBytes (some r.layers) src (ver+u.2.2*2) 2)) :
    Succeeds (roleImports src v r d) := by
  unfold roleImports
  split
  · exact ⟨_,rfl⟩
  · simp only [hs,hv,bind,Except.bind]
    apply collect_ok _ _ _ _ nod
    intro u
    obtain ⟨name,⟨b,symbol⟩,⟨raw,half⟩⟩ := cells _ u.property
    simp only [symbol]
    apply import_ok _ _ _ _ _ _ name
    exact ⟨raw,by simp [versionBytes,half,bind,Except.bind,pure,Except.pure]⟩

end CacheVersions
