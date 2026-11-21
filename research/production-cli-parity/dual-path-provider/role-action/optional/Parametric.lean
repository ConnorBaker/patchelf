module
import all Patchelf.Elf.Basic
public import Patchelf.CLI.PathOccurrences
public import Patchelf.Elf.PathRoleRequest
public section
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI PathOccurrences MappedPathSet
namespace ParametricRole
namespace Old
def normalize : PathNameMeaning → PathNameMeaning :=
  mapStrings fun refs => refs.filter (fun r => !pathTag r.1) ++ paths refs

/-- Explicit semantic Some always creates one present path, even for empty text. -/
def someMeaning (before : PathNameMeaning) (text : ByteArray) (force : Bool) : PathNameMeaning :=
  mapStrings (fun refs => refs.filter (fun r => !pathTag r.1) ++
    #[(if force then 15 else 29,some text)]) before

/-- The ordinary empty command leaves an absent role absent; present roles get
one present-empty path. Nonempty requests are the ordinary semantic Some. -/
def setMeaning (before : PathNameMeaning) (text : ByteArray) (force : Bool) : PathNameMeaning :=
  mapStrings (fun refs => refs.filter (fun r => !pathTag r.1) ++
    if text.isEmpty && (paths refs).isEmpty then #[] else #[(if force then 15 else 29,some text)]) before

def request (requested : Option (Nat × ByteArray))
    (names : List (ByteArray × ByteArray)) (old : PathRoleValue) : PathRoleValue :=
  let retained := if names.isEmpty then old.retained else old.retained.map fun (k,n) =>
    (k, if k == 1 then (names.reverse.lookup n).getD n else n)
  let paths := match requested with
    | none => #[]
    | some (tag,text) => if text.isEmpty && old.paths.isEmpty then #[]
      else #[(tag,(StringTable.findNullFrom text 0 0).getD text)]
  ⟨retained,paths⟩

def goal (src : ByteArray) (s : PathNameSource) (raw : ByteArray) (force : Bool) :
    Except String PathNameMeaning := do
  if !multiple s then
    let meaning := if raw.data.contains 0 then Old.someMeaning else Old.setMeaning
    return meaning s.meaning (InterpSection.visible raw) force
  let linked ← s.linked.mapM fun r => roleGoal src s.view r true raw force
  let worlds ← s.worlds.mapM fun (page,roles) => do
    return (page, ← roles.mapM (fun r => roleGoal src s.view r false raw force))
  return Old.normalize {s.meaning with linked,worlds}

end Old
private theorem countedPresence (raw : ByteArray) :
    (!raw.data.contains 0 && (InterpSection.visible raw).isEmpty) = raw.isEmpty := by
  cases hn : raw.data.contains 0
  · have clean : StringTable.NoNullBytes raw := by
      intro i hi
      have mem : raw.data[i.val] ∈ raw.data := Array.getElem_mem ..
      rw [show raw.data[i.val] = 0 from hi] at mem
      rw [Array.contains_eq_true_of_mem mem] at hn; contradiction
    simp [InterpSection.visible,StringTable.findNullFrom_none_of_noNullBytes raw clean]
  · have ne : raw ≠ ByteArray.empty := by intro h; subst raw; have mem := Array.contains_iff_mem.mp hn; change (0 : UInt8) ∈ #[] at mem; exact Array.not_mem_empty _ mem
    simp [ByteArray.isEmpty,ne]


theorem request_eq (req names) (old : PathRoleValue ByteArray) :
    old.request req names = Old.request req names old := by
  cases req <;> rfl

theorem normalize_eq (m : PathNameMeaning) :
    MappedPathSet.normalize m = Old.normalize m := by
  simp only [MappedPathSet.normalize,Old.normalize,observe_eq,paths]

theorem some_eq (m : PathNameMeaning) (text force) :
    MappedPathSet.someMeaning m text force = Old.someMeaning m text force := by
  simp [MappedPathSet.someMeaning,Old.someMeaning,requestMeaning,observe_eq,PathRoleValue.setPath]

theorem set_eq (m : PathNameMeaning) (text force) :
    MappedPathSet.setMeaning m text force = Old.setMeaning m text force := by
  simp only [MappedPathSet.setMeaning,Old.setMeaning,requestMeaning,observe_eq,PathRoleValue.setPath,paths]
  rfl

theorem allGoals (src : ByteArray) (s : PathNameSource) (raw force) :
    PathOccurrences.goal src s raw force = Old.goal src s raw force := by
  unfold PathOccurrences.goal Old.goal
  split
  · have k := countedPresence raw
    cases hn : raw.data.contains 0 <;> simp only [hn,Bool.not_false,Bool.not_true,Bool.true_and,
      Bool.false_and,if_false,if_true,Bool.false_eq_true] at k ⊢
    · rw [←k]; exact congrArg pure (set_eq ..)
    · rw [←k]; exact congrArg pure (some_eq ..)
  · simp only [normalize_eq]

theorem single (src : ByteArray) (s : PathNameSource) (raw force)
    (one : PathOccurrences.multiple s = false) :
    PathOccurrences.goal src s raw force = .ok (MappedPathSet.mapStrings (fun refs =>
      let r := (observePathRole refs).setPath (if force then 15 else 29)
        (some (InterpSection.visible raw)) raw.isEmpty
      r.retained ++ r.paths) s.meaning) := by
  simp [PathOccurrences.goal,one,requestMeaning,pure,Except.pure]
end ParametricRole
