import Mathlib.Data.Set.Lattice.Indexed
import Editor.Dynamic

namespace NameAssignment
/-- Each occurrence supplies its independently elected pool and its requested spelling. -/
abbrev Use := ByteArray × ByteArray
def spelling (use : Use) (i : Nat) := (Editor.StringPool.lookup use.1 i).toOption

/-- All constraints on one physical index, including the caller's encoding and byte-retention license. -/
def fiber (uses : List Use) (license : Nat → Bool) : Set Nat :=
  {i | license i} ∩ ⋂ u : {u : Use // u ∈ uses}, (spelling u.val) ⁻¹' {some u.val.2}

def accepts (uses : List Use) (license : Nat → Bool) (i : Nat) : Bool :=
  license i && uses.all (fun u => spelling u i == some u.2)

theorem accepts_iff : accepts uses license i ↔ i ∈ fiber uses license := by
  simp [fiber, accepts, Set.mem_iInter]

def select (candidates : List Nat) (uses : List Use) (license : Nat → Bool) : Option Nat :=
  candidates.find? (accepts uses license)

theorem complete : (select candidates uses license).isSome ↔
    ({i | i ∈ candidates} ∩ fiber uses license).Nonempty := by
  simp only [select, List.find?_isSome, accepts_iff, Set.nonempty_def, Set.mem_inter_iff, Set.mem_ofPred_eq]

/-- The chosen word respects the license and reads back every occurrence in the original sequence. -/
theorem selected (h : select candidates uses license = some i) :
    i ∈ candidates ∧ license i ∧ uses.map (spelling · i) = uses.map (fun u => some u.2) := by
  have ok : license i ∧ ∀ u ∈ uses, spelling u i = some u.2 := by
    simpa [accepts] using (List.find?_some h)
  exact ⟨List.mem_of_find?_eq_some h, ok.1, List.map_inj_left.mpr ok.2⟩

/-- A shared word on the public symbol-owner profile. Elect the named and linked pools independently.
    The caller supplies the elected field, available offsets, and original byte subscribers. -/
def namedAndLinked (src namedTarget linkedTarget : ByteArray) (candidates : List Nat)
    (word : Editor.Header.Area) (retained : List Editor.Header.Area) : Except String (Option Nat) := do
  let (_,_,named) ← Editor.Dynamic.neededInput src
  let (_,linked,_,_) ← Editor.Dynamic.symbolOwners src
  let license (i : Nat) := i < 256^word.len && Editor.Header.preserves src retained
    [(word.pos,(Editor.Header.format src).encode i word.len)]
  return select candidates [(named,namedTarget), (linked.file.bytes src,linkedTarget)] license

end NameAssignment
