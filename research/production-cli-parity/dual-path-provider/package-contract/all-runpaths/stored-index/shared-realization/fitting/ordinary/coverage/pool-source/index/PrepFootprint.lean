import IndexSchedule
open Patchelf Elf ClassView StoredNeeded
namespace PoolIndex

def roleFoot (r : PathNameRole) : PathNameRole := {r with strings := #[], uses := #[], symbols := r.symbols.map fun ns => Array.replicate ns.size none}
def footprint (s : PathNameSource) : PathNameSource :=
  {s with symbols := #[]
          linked := s.linked.map roleFoot
          worlds := s.worlds.map fun (page,rs) => (page,rs.map roleFoot)}

theorem role_foot : roleAt input v (roleFoot r) linked tag pp ra cells syms counted =
    roleAt input v r linked tag pp ra cells syms counted := by
  simp only [roleAt,roleFoot,Array.isEmpty,Array.size_map,Array.forIn_map,Array.size_replicate]
  rfl

theorem prepare_foot : prepareAt input (footprint s) tag pp ra cells syms counted =
    prepareAt input s tag pp ra cells syms counted := by
  obtain ⟨v,declared,linked,worlds⟩ := s
  simp only [footprint,prepareAt,Array.forIn_map,List.forIn_map,role_foot]
end PoolIndex
