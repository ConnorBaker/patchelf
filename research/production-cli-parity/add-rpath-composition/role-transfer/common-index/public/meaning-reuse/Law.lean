import Candidate
open Patchelf Elf CLI ClassView MappedPathSet

namespace OrdinaryAdd

def meaning (s : PathNameSource) (append : PathStrings → ByteArray) :=
  mapStrings (fun refs => (observePathRole refs).retained ++ #[(29,some (append refs))]) s.meaning

def goals (m : PathNameMeaning) :=
  ((m.linked.toList ++ m.worlds.flatMap Prod.snd).map
    (fun refs => (refs.back?.bind Prod.snd).getD {})).toArray

theorem goals_meaning (s : PathNameSource) (append : PathStrings → ByteArray) :
    goals (meaning s append) =
      ((s.linked.toList ++ s.worlds.flatMap Prod.snd).map (fun r => append r.strings)).toArray := by
  simp [goals,meaning,mapStrings,PathNameSource.meaning,List.map_flatMap,List.flatMap_map,
    Function.comp_def,List.map_map]

/-- All inputs and both Except outcomes of the actual ordinary producer. -/
theorem derived_eq (a : FlagArgs) (opts : Options) (src : ByteArray) (e : ElfFile)
    (s : PathNameSource) (arg named : ByteArray) :
    Candidate.storedRoleAppend a opts src e s arg named = storedRoleAppend a opts src e s arg named := by
  have h := goals_meaning s (fun refs => appendPathComponent ((ShrinkPath.occurrences refs Prod.fst Prod.snd).1.join.getD {}) arg)
  dsimp only [goals,meaning] at h
  simp only [Candidate.storedRoleAppend,storedRoleAppend,h]
  rfl

end OrdinaryAdd
