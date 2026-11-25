import Mathlib.Data.Set.Lattice.Indexed
import Editor.Header
import Editor.StringPool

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

/-- Retain the subscribers of one elected word at its original encoded width and byte order. -/
def wordLicense (src : ByteArray) (word : Editor.Header.Area) (retained : List Editor.Header.Area)
    (i : Nat) : Bool := i < 256^word.len && Editor.Header.preserves src retained
      [(word.pos,(Editor.Header.format src).encode i word.len)]

def selectWord (src : ByteArray) (word : Editor.Header.Area) (retained : List Editor.Header.Area)
    (candidates : List Nat) (uses : List Use) :=
  select candidates uses (wordLicense src word retained)

theorem selectWord_complete : (selectWord src word retained candidates uses).isSome ↔
    ({i | i ∈ candidates} ∩ fiber uses (wordLicense src word retained)).Nonempty := complete

end NameAssignment
