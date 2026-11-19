import NeededMeaning
namespace ElfDenotation.LocalRoles.SimultaneousNeeded
open RoleCore

/-- A finite function; repeated request keys are rejected, not silently sequenced. -/
structure Replacements where
  entries : List (Text × Text)
  unique : (entries.map Prod.fst).Nodup

def checked (entries : List (Text × Text)) : Option Replacements :=
  if unique : (entries.map Prod.fst).Nodup then some ⟨entries,unique⟩ else none

def Replacements.replace (request : Replacements) (original : Text) : Text :=
  (request.entries.lookup original).getD original

def Replacements.applyNeeded (request : Replacements) (original : List Text) : List Text :=
  original.map request.replace

def Replacements.applyLocal (request : Replacements) (original : NeededMeaning.Meaning) : NeededMeaning.Meaning :=
  {original with needed := request.applyNeeded original.needed}

open Replacements

private theorem lookup_of_member (entries : List (Text × Text)) (key value : Text)
    (unique : (entries.map Prod.fst).Nodup) (member : (key,value) ∈ entries) :
    entries.lookup key = some value := by
  induction entries with
  | nil => cases member
  | cons pair tail ih =>
    rcases pair with ⟨head,target⟩
    have distinct := List.nodup_cons.mp unique
    rcases List.mem_cons.mp member with same | member
    · cases same; simp
    · have different : key ≠ head := by
        intro same
        exact distinct.1 (List.mem_map.mpr ⟨(key,value),member,same⟩)
      have unequal : (key == head) = false := beq_eq_false_iff_ne.mpr different
      rw [List.lookup_cons,unequal]
      exact ih distinct.2 member

theorem replace_member (request : Replacements) (member : (old,new) ∈ request.entries) :
    request.replace old = new := by
  simp [replace,lookup_of_member request.entries old new request.unique member]

theorem replace_nohit (request : Replacements) (original : Text)
    (absent : original ∉ request.entries.map Prod.fst) : request.replace original = original := by
  have missing : request.entries.lookup original = none := by
    apply List.lookup_eq_none_iff.mpr
    intro pair member
    have different : original ≠ pair.1 := by
      intro same
      exact absent (List.mem_map.mpr ⟨pair,member,same.symm⟩)
    simpa using different
  simp [replace,missing]

@[simp] theorem needed_effect (request : Replacements) (original : NeededMeaning.Meaning) :
    (request.applyLocal original).needed = original.needed.map request.replace := rfl
@[simp] theorem runpath_frame (request : Replacements) (original : NeededMeaning.Meaning) :
    (request.applyLocal original).runpath = original.runpath := rfl
@[simp] theorem length_effect (request : Replacements) (original : List Text) :
    (request.applyNeeded original).length = original.length := by simp [applyNeeded]
theorem occurrence_effect (request : Replacements) (original : List Text) (i : Nat) :
    (request.applyNeeded original)[i]? = original[i]?.map request.replace := by simp [applyNeeded]
theorem append_effect (request : Replacements) (left right : List Text) :
    request.applyNeeded (left ++ right) = request.applyNeeded left ++ request.applyNeeded right := by
  simp [applyNeeded]
theorem duplicates (request : Replacements) (original : Text) (count : Nat) :
    request.applyNeeded (List.replicate count original) = List.replicate count (request.replace original) := by
  simp [applyNeeded]
theorem nohit (request : Replacements) (original : List Text)
    (absent : ∀ name ∈ original, name ∉ request.entries.map Prod.fst) :
    request.applyNeeded original = original := by
  change original.map request.replace = original
  simpa only [List.map_id'] using List.map_congr_left (fun name member => replace_nohit request name (absent name member))

def empty : Replacements := ⟨[],by simp⟩
@[simp] theorem empty_identity (original : NeededMeaning.Meaning) : empty.applyLocal original = original := by
  cases original with
  | mk names path =>
    change (⟨empty.applyNeeded names,path⟩ : NeededMeaning.Meaning) = ⟨names,path⟩
    rw [nohit empty names (by simp [empty])]

theorem identity (request : Replacements) (same : ∀ pair ∈ request.entries, pair.2 = pair.1)
    (original : NeededMeaning.Meaning) : request.applyLocal original = original := by
  have unchanged (name : Text) : request.replace name = name := by
    cases found : request.entries.lookup name with
    | none => simp [Replacements.replace,found]
    | some value =>
      obtain ⟨prior,later,decomposition,_⟩ := List.lookup_eq_some_iff.mp found
      have equal := same (name,value) (by rw [decomposition]; simp)
      simpa [Replacements.replace,found] using equal
  cases original with
  | mk names path =>
    change (⟨names.map request.replace,path⟩ : NeededMeaning.Meaning) = ⟨names,path⟩
    have namesEq : names.map request.replace = names := by
      simpa only [List.map_id'] using List.map_congr_left (fun name _ => unchanged name)
    rw [namesEq]

#print axioms replace_member
#print axioms replace_nohit
#print axioms occurrence_effect
#print axioms nohit
#print axioms empty_identity
#print axioms identity
end ElfDenotation.LocalRoles.SimultaneousNeeded
