import Patchelf.CLI.PathOccurrences
import Patchelf.CLI.PathRows

open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI

-- Actual request on a role with one selected index and no secondary update.
theorem single_role (src raw written old : ByteArray) (v : View) (r : PathNameRole) (linked force : Bool)
    (i tag : Nat) (select : ShrinkPath.occurrences r.strings.zipIdx (·.1.1) Prod.snd (!force) = (some i,none))
    (read : r.strings[i]? = some (tag,some old)) :
    PathOccurrences.roleGoal src v r linked raw force written =
      .ok (r.strings.set! i (if force then 15 else 29, some written)) := by
  by_cases same : old == raw <;> simp [PathOccurrences.roleGoal, select, read, same] <;> rfl

-- The exact mapIdx expression in replaceMultiplePathsBytes, including both distinct edits.
theorem row_updates (rows : Array DynEntry) (i : Nat) (also : Option Nat) (tag : DynTag) (dest : Nat) :
    (rows.mapIdx fun n d => if n == i then ({tag, value := dest.toUInt64} : DynEntry)
      else if also == some n then {d with value := dest.toUInt64} else d) =
    (also.elim rows (fun j => rows.modify j fun d => {d with value := dest.toUInt64})).setIfInBounds i
      {tag, value := dest.toUInt64} := by
  cases also <;> apply Array.ext <;> simp [Option.elim]
  all_goals
    intro j h _
    simp [Array.getElem_setIfInBounds, Array.getElem_modify, h, eq_comm (a := j) (b := i)]

#print axioms single_role
#print axioms row_updates

theorem final_from_array (rows : Array DynEntry) (tag : DynTag) :
    finalTagIndex rows tag = rows.zipIdx.findSomeRev? (fun (r,i) => if r.tag == tag then some i else none) := by
  simp only [finalTagIndex, Array.findSomeRev?_eq_findSome?_reverse, ← Array.findSome?_toList,
    Array.toList_reverse, Array.toList_zipIdx]

#print axioms final_from_array

theorem target_eq (e : ElfFile) (rows : Array DynEntry) (i : Nat) (also : Option Nat)
    (tag : DynTag) (dest : Nat) (pool : StringTable) :
    (let updated := rows.mapIdx fun n d => if n == i then ({tag, value := dest.toUInt64} : DynEntry)
       else if also == some n then {d with value := dest.toUInt64} else d
     Adapter.applyOpt (Adapter.applyOpt e e.dynamicIdx (some updated) .dynamic) e.dynstrIdx (some pool) .strtab) =
    dynamicRowImage e (also.elim rows fun j => rows.modify j fun d => {d with value := dest.toUInt64})
      (some i) ⟨tag,dest.toUInt64⟩ (some pool) := by
  dsimp only
  rw [row_updates]
  rfl

#print axioms target_eq
