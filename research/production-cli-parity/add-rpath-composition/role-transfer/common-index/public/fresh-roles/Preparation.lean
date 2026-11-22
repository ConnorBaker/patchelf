import Patchelf.Elf.MappedPathSet
open Patchelf Elf ClassView StoredNeeded MappedPathSet
namespace VersionSupport
abbrev ObjectKey := Span × List LoadPages × Nat × Except String Nat
def objectKey (r : PathNameRole) : ObjectKey :=
  (r.extent,r.layers,r.symbols.foldl (fun n names => max n names.size) 0,
    dynamicValue r.rows 6 "ambiguous object symbols" "missing object symbols")

end VersionSupport
open VersionSupport
namespace StoredPreflight

def roleKey (r : PathNameRole) := (objectKey r,(r.rows.filter (·.1 == 0x6ffffffe)).isEmpty && r.uses.isEmpty)
def roster (s : PathNameSource) := s.worlds.map fun (page,rs) => (page,rs.map roleKey)

structure SameSelectors (s t : PathNameSource) : Prop where
  view : t.view = s.view
  linked : t.linked.map (·.extent) = s.linked.map (·.extent)
  mapped : roster t = roster s

end StoredPreflight
