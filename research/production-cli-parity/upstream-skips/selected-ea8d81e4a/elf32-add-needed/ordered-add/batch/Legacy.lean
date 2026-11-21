import Patchelf.Elf.OrderedAdd
open Patchelf Elf ClassView
namespace OrderedAdd
def addRows (old : ByteArray) (poolAddr poolSize : Nat) (rs : Array Row) :=
  #[(1,old.size)] ++ rs.map (moved poolAddr poolSize)

abbrev added (name : ByteArray) := addedDynamicStrings [name]

theorem spell {old raw : ByteArray} {rs : Array Row} (before : refStrings old rs pathStringTag=.ok refs) :
    refStrings (old++raw.push 0) (addRows old va (old.size+raw.size+1) rs) pathStringTag=.ok (added raw refs) := by
  have one : nameSet [raw]=[raw] := by simp [nameSet,List.eraseDups,List.eraseDupsBy,List.eraseDupsBy.loop]
  simpa [pack,addRows,added,addedDynamicStrings,one] using pack_spell old va rs raw [] before (old.size+raw.size+1)

end OrderedAdd
