import DefinedRoles
open Patchelf Elf ClassView MappedPathSet
namespace DefinedPool

def roles (s : PathNameSource) := s.linked.toList ++ s.worlds.flatMap Prod.snd

/-- Section and runtime rosters count separately. Unknown tags are excluded unless
the reader classified them as dynamic strings. -/
def ordinary (r : PathNameRole) (k : Nat) :=
  k ≤ 37 || [0x6ffffef5,0x6ffffff9,0x6ffffffa,0x6ffffffb,0x6ffffffe,0x6fffffff,0x6ffffff0].contains k ||
    r.strings.any (·.1 == k)

theorem admitted (s : PathNameSource) (defs : Bool) :
    supported s true defs = ((roles s).all fun r => r.rows.all fun (k,_) =>
      ordinary r k || (defs && verdefTag k)) := by
  simp [supported,roles,ordinary,verdefTag,List.all_flatMap,Array.all_toList,
    Bool.or_assoc,Bool.or_left_comm,Bool.or_comm]

def extraTags (s : PathNameSource) := (roles s).flatMap fun r =>
  r.rows.toList.filterMap fun (k,_) => if ordinary r k then none else some k

theorem tagInventory (s : PathNameSource) (defs : Bool) :
    supported s true defs = ((extraTags s).all fun k => defs && verdefTag k) := by
  rw [admitted]
  simp only [extraTags,List.all_flatMap,List.all_filterMap]
  congr 1
  funext r
  rw [← Array.all_toList]
  congr 1
  funext row
  cases ordinary r row.1 <;> simp

end DefinedPool
