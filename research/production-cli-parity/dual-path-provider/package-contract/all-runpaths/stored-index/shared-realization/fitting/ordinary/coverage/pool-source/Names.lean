import Patchelf.Elf.SourceInsertion.AppendNames
import Patchelf.Elf.MappedPathSet
open Patchelf Elf ClassView Research.ProductionInsertion
namespace PoolReferents

def relocated (addr size : Nat) (r : Nat × Nat) :=
  (r.1, if r.1 == 5 then addr else if r.1 == 10 then size else r.2)

theorem role {pool tail : ByteArray} {rows : Array (Nat × Nat)}
    (readable : ∀ r ∈ rows, pathStringTag r.1 = true → ((StringTable.mk pool).lookup r.2).isSome) :
    pathRoleStrings (pool ++ tail) (rows.map (relocated addr size)) = pathRoleStrings pool rows := by
  simp only [pathRoleStrings, bind_pure,Array.forIn_map]
  apply Array.forIn'_congr rfl rfl
  intro ⟨t,i⟩ mem acc
  by_cases h : pathStringTag t = true
  · have a : t ≠ 5 := fun e => by subst t; contradiction
    have b : t ≠ 10 := fun e => by subst t; contradiction
    obtain ⟨n,seen⟩ := Option.isSome_iff_exists.mp (readable _ mem h)
    simp [relocated, h, a, b, seen, retained_pool_read _ tail _ _ seen]
  · simp [relocated,h]
end PoolReferents
