import Editor.Dynamic

open Editor Editor.Dynamic
namespace LatePaths

private def tagged (row : Role × ByteArray) : Option (Role × ByteArray) :=
  match row.1 with
  | .dynamic t => if t == 15 || t == 29 then some row else none
  | _ => none

def paths (file : ByteArray) := (·.filterMap tagged) <$> observe file

private theorem tagged_replace (ps : List (ByteArray × ByteArray)) (row : Role × ByteArray) :
    tagged (replaceNeeded ps row) = tagged row := by
  obtain ⟨r,n⟩ := row
  cases r with
  | dynamic t =>
    by_cases h : t = 1
    · subst t; rfl
    · simp [replaceNeeded,h]
  | _ => rfl

theorem preservedByReplace {src out ps pg kept}
    (edit : Dynamic.edit src (replaceNeeded ps) pg kept = .ok out) :
    paths out = paths src := by
  obtain ⟨rows,input,result⟩ := (edit_reads edit).1
  simp only [paths,input,result]
  change Except.ok _ = Except.ok _
  congr 1
  simp [List.filterMap_map,Function.comp_def,tagged_replace]

private theorem tagged_kept (ns : List ByteArray) (row : Role × ByteArray)
    (yes : tagged row ≠ none) : keepName false ns row = true := by
  obtain ⟨r,n⟩ := row
  cases r with
  | dynamic t =>
    by_cases a : t = 15
    · subst t; rfl
    by_cases b : t = 29
    · subst t; rfl
    simp [tagged,a,b] at yes
  | _ => rfl

theorem preservedByRemoveNeeded {src out ns}
    (edit : Dynamic.remove src false ns = .ok out) : paths out = paths src := by
  obtain ⟨rows,input,result⟩ := (remove_reads edit).2
  simp only [paths,input,result]
  change Except.ok _ = Except.ok _
  congr 1
  change (rows.filter _).filterMap tagged = rows.filterMap tagged
  rw [List.filterMap_filter]
  congr 1
  funext row
  by_cases h : tagged row = none <;> simp [h,tagged_kept] <;>
    first | simp [tagged_kept ns row h] | split <;> rfl

theorem preservedByAddNeeded {src out names}
    (edit : Prepended src out 1 names false) : paths out = paths src := by
  obtain ⟨rows,_,input,result,_⟩ := edit
  simp only [paths,input,result]
  change Except.ok _ = Except.ok _
  congr 1
  simp [insertedNames,tagged]

end LatePaths
