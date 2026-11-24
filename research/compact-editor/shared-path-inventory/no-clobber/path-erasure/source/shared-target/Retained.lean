import Editor.SymbolRename
import Batteries.Tactic.OpenPrivate
open Editor Dynamic
open private keep from Editor.Dynamic
namespace Retained

def atTag (tag : Nat) (ns : Observations) := ns.filterMap fun (r,n) => if r = .dynamic tag then some n else none
abbrev Same (tag : Nat) (src out : ByteArray) := (atTag tag <$> observe out) = (atTag tag <$> observe src)

theorem replace {src out pairs page keepPool} (tag : Nat) (other : tag ≠ 1)
    (h : Dynamic.edit src (replaceNeeded pairs) page keepPool = .ok out) : Same tag src out := by
  obtain ⟨ns,source,final⟩ := (edit_reads h).1
  unfold Same
  rw [source,final]
  apply congrArg Except.ok
  clear h source final
  induction ns with
  | nil => rfl
  | cons a tail ih =>
    rcases a with ⟨role,n⟩
    simp only [atTag,List.map_cons,List.filterMap_cons] at ih ⊢
    cases role <;> simp_all [replaceNeeded]
    rename_i k
    cases k with
    | zero => simp
    | succ k => cases k <;> simp [Ne.symm other]

theorem removeNeeded {src out names} (tag : Nat) (other : tag ≠ 1)
    (h : Dynamic.remove src false names = .ok out) : Same tag src out := by
  obtain ⟨ns,source,final⟩ := (remove_reads h).2
  unfold Same
  rw [source,final]
  apply congrArg Except.ok
  clear h source final
  induction ns with
  | nil => rfl
  | cons a tail ih =>
    rcases a with ⟨role,n⟩
    cases role <;> simp_all [atTag,keepName,keep,List.filter_cons]
    rename_i k
    by_cases equality : k = tag <;> simp_all <;>
      split <;> simp_all

theorem addNeeded {src out names} (tag : Nat) (other : tag ≠ 1)
    (h : Prepended src out 1 names false) : Same tag src out := by
  obtain ⟨before,_,source,final,_⟩ := h
  unfold Same
  rw [source,final]
  apply congrArg Except.ok
  simp [atTag,insertedNames,Ne.symm other]

theorem rename (tag : Nat) (r : SymbolRename.Reading) (pairs : SymbolRename.NameMap) :
    atTag tag (SymbolRename.renamed r pairs).otherNames = atTag tag r.otherNames := by
  simp only [SymbolRename.renamed]
  induction r.otherNames with
  | nil => rfl
  | cons a tail ih =>
    rcases a with ⟨role,n⟩
    cases role <;> simp_all [atTag,SymbolRename.request]
    rename_i k
    simp [show (Role.dynamic k == Role.symbol) = false from rfl, List.filterMap_cons,ih]

end Retained
