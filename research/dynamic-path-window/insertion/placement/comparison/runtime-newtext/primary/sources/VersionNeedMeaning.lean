import SimultaneousNeeded
namespace ElfDenotation.LocalRoles.VersionNeed
open RoleCore SimultaneousNeeded

/-- Complete interpreted Vernaux payload. `other` retains every index/hidden bit. -/
structure Aux where
  name : Text
  hash : UInt32
  flags : UInt16
  other : UInt16
  deriving DecidableEq

/-- One actual version-needed occurrence; duplicate filenames remain distinct. -/
structure Need where
  filename : Text
  revision : UInt16
  aux : List Aux
  deriving DecidableEq

/-- The checked runtime reader's result type, without physical coordinates. -/
structure Meaning where
  needed : List Text
  versionNeeds : List Need
  deriving DecidableEq

def filenames (source : Meaning) : List Text :=
  source.needed ++ source.versionNeeds.map Need.filename

def replaceNeed (request : Replacements) (source : Need) : Need :=
  {source with filename := request.replace source.filename}

/-- Apply the finite function once to each ORIGINAL filename in both domains. -/
def apply (request : Replacements) (source : Meaning) : Meaning :=
  ⟨request.applyNeeded source.needed, source.versionNeeds.map (replaceNeed request)⟩

/-- Identity concerns the union of observed filenames, not only DT_NEEDED. -/
def Identity (request : Replacements) (source : Meaning) : Prop :=
  ∀ filename ∈ filenames source, request.replace filename = filename

instance (request : Replacements) (source : Meaning) : Decidable (Identity request source) :=
  inferInstanceAs (Decidable (∀ filename ∈ filenames source, request.replace filename = filename))

/-- Exact ordered effect, including complete auxiliary payload and multiplicity. -/
def Effect (request : Replacements) (source target : Meaning) : Prop :=
  target = apply request source

instance (request : Replacements) (source target : Meaning) : Decidable (Effect request source target) :=
  inferInstanceAs (Decidable (target = apply request source))

@[simp] theorem apply_needed (request : Replacements) (source : Meaning) :
    (apply request source).needed = source.needed.map request.replace := rfl
@[simp] theorem apply_versions (request : Replacements) (source : Meaning) :
    (apply request source).versionNeeds = source.versionNeeds.map (replaceNeed request) := rfl
@[simp] theorem replaceNeed_filename (request : Replacements) (source : Need) :
    (replaceNeed request source).filename = request.replace source.filename := rfl
@[simp] theorem replaceNeed_revision (request : Replacements) (source : Need) :
    (replaceNeed request source).revision = source.revision := rfl
@[simp] theorem replaceNeed_aux (request : Replacements) (source : Need) :
    (replaceNeed request source).aux = source.aux := rfl

theorem apply_filenames (request : Replacements) (source : Meaning) :
    filenames (apply request source) = (filenames source).map request.replace := by
  simp [filenames, apply, Replacements.applyNeeded, List.map_map, replaceNeed]

theorem version_occurrence (request : Replacements) (source : Meaning) (i : Nat) :
    (apply request source).versionNeeds[i]? = source.versionNeeds[i]?.map (replaceNeed request) := by
  simp [apply]

theorem version_payload_frame (request : Replacements) (source : Meaning) :
    (apply request source).versionNeeds.map (fun n => (n.revision,n.aux)) =
      source.versionNeeds.map (fun n => (n.revision,n.aux)) := by
  simp [apply,List.map_map,replaceNeed]

theorem occurrence_counts (request : Replacements) (source : Meaning) :
    (apply request source).needed.length = source.needed.length ∧
    (apply request source).versionNeeds.length = source.versionNeeds.length := by
  simp [apply,Replacements.applyNeeded]

private theorem map_fixed {α : Type} (f : α → α) (values : List α) :
    values.map f = values ↔ ∀ x ∈ values, f x = x := by
  induction values with
  | nil => simp
  | cons head tail ih => simp [ih]

theorem apply_identity_iff (request : Replacements) (source : Meaning) :
    apply request source = source ↔ Identity request source := by
  constructor
  · intro same
    have names := congrArg filenames same
    rw [apply_filenames] at names
    exact (map_fixed request.replace (filenames source)).mp names
  · intro fixed
    have needed : source.needed.map request.replace = source.needed :=
      (map_fixed _ _).mpr (fun name member => fixed name (List.mem_append_left _ member))
    have versions : source.versionNeeds.map (replaceNeed request) = source.versionNeeds := by
      apply (map_fixed _ _).mpr
      intro entry member
      have unchanged := fixed entry.filename (List.mem_append_right _ (List.mem_map.mpr ⟨entry,member,rfl⟩))
      simp [replaceNeed,unchanged]
    cases source
    simp_all [apply,Replacements.applyNeeded]

theorem effect_identity_iff (request : Replacements) (source : Meaning) :
    Effect request source source ↔ Identity request source := by
  simpa [Effect,eq_comm] using apply_identity_iff request source

#print axioms apply_filenames
#print axioms version_occurrence
#print axioms version_payload_frame
#print axioms occurrence_counts
#print axioms apply_identity_iff
#print axioms effect_identity_iff
end ElfDenotation.LocalRoles.VersionNeed
