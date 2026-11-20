import Patchelf.CLI.Flags
open Patchelf Patchelf.Elf ClassView
namespace CompoundAction

/-- The phase after SET: providers are renamed once, then normalized additions
are prepended. The caller supplies PathOccurrences.goal at the real SET stage. -/
def mapRow (f : ByteArray → ByteArray) (r : Nat × Option ByteArray) :=
  (r.1,if r.1 == 1 then r.2.map f else r.2)
def step (f : ByteArray → ByteArray) (leading : PathStrings) (rows : PathStrings) :=
  leading ++ rows.map (mapRow f)
def leading (names : List ByteArray) : PathStrings :=
  (addedDynamicStrings names #[]).map fun (tag,text) => (tag,some text)
def request (a : Patchelf.CLI.FlagArgs) (m : PathNameMeaning) : PathNameMeaning :=
  MappedPathSet.mapStrings (step (StoredNeeded.rename a.replacements)
    (leading (a.byteStrings "--add-needed"))) m

def expected (a : Patchelf.CLI.FlagArgs) (src : ByteArray) (s : PathNameSource)
    (raw : ByteArray) (force : Bool) : Except String PathNameMeaning :=
  request a <$> Patchelf.CLI.PathOccurrences.goal src s raw force

def versionRequest (a : Patchelf.CLI.FlagArgs) := PathVersionNeeds.providers a.replacements

theorem mapRow_id (r : Nat × Option ByteArray) : mapRow id r = r := by
  rcases r with ⟨tag,text⟩; simp [mapRow]
theorem mapRow_comp (f g : ByteArray → ByteArray) (r : Nat × Option ByteArray) :
    mapRow g (mapRow f r) = mapRow (g ∘ f) r := by
  rcases r with ⟨tag,text⟩; simp [mapRow,Function.comp_def]; split <;> simp_all <;> rfl

theorem step_identity (rows : PathStrings) : step id #[] rows = rows := by
  have h : mapRow id = id := funext mapRow_id
  simp [step,h]
theorem step_composition (f g : ByteArray → ByteArray) (a b rows : PathStrings) :
    step g b (step f a rows) = step (g ∘ f) (b ++ a.map (mapRow g)) rows := by
  have h : mapRow g ∘ mapRow f = mapRow (g ∘ f) := funext (mapRow_comp f g)
  simp only [step,Array.map_append,Array.map_map,Array.append_assoc,h]
def liftRow (r : Nat × ByteArray) : Nat × Option ByteArray := (r.1,some r.2)
def plainRow (f : ByteArray → ByteArray) (r : Nat × ByteArray) :=
  (r.1,if r.1 == 1 then f r.2 else r.2)

theorem actual_added_action (a : Patchelf.CLI.FlagArgs) (rows : Array (Nat × ByteArray)) :
    step (StoredNeeded.rename a.replacements) (leading (a.byteStrings "--add-needed"))
      (rows.map liftRow) =
    (addedDynamicStrings (a.byteStrings "--add-needed")
      (rows.map (plainRow (StoredNeeded.rename a.replacements)))).map liftRow := by
  have h : mapRow (StoredNeeded.rename a.replacements) ∘ liftRow =
      liftRow ∘ plainRow (StoredNeeded.rename a.replacements) := by
    funext r
    rcases r with ⟨tag,text⟩
    simp only [Function.comp_apply,mapRow,liftRow,plainRow]
    split <;> rfl
  simp [step,leading,addedDynamicStrings,Array.map_append,Array.map_map,h] <;> rfl

def versionMap (f : ByteArray → ByteArray) (source : PathVersionNeeds.Meaning) : PathVersionNeeds.Meaning :=
  let entries := List.map fun (d : PathVersionNeeds.Demand) => (f d.1,d.2)
  (source.1.map entries,source.2.map fun (page,roles) => (page,roles.map entries))
theorem actual_version_action (a : Patchelf.CLI.FlagArgs) (source : PathVersionNeeds.Meaning) :
    versionRequest a source = versionMap (StoredNeeded.rename a.replacements) source := by rfl

theorem version_composition (f g : ByteArray → ByteArray) (source : PathVersionNeeds.Meaning) :
    versionMap g (versionMap f source) = versionMap (g ∘ f) source := by
  rcases source with ⟨linked,worlds⟩
  simp [versionMap,List.map_map,Function.comp_def]
#print axioms actual_added_action
#print axioms actual_version_action
#print axioms version_composition
#print axioms step_identity
#print axioms step_composition
end CompoundAction
