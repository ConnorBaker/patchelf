import ElectionNames
open Patchelf.Elf ClassView StoredNeeded MappedRequirements VersionReference
namespace Mixed
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
deriving instance ReflBEq, LawfulBEq for Request
deriving instance ReflBEq, LawfulBEq for Binding

/-- The binding at the relocation-selected ordinal; the GET is partial if the
role or the version table or the particular ordinal is missing. -/
def atOrdinal (s : Source) (ps : List Names) (role ordinal : Nat) : Option Binding :=
  ((s.meaning ps).2.2.2.2.2[role]?.join).bind (·[ordinal]?)

theorem ordinal_action (s : Source) (r i : Nat) (ps : List Names) :
    atOrdinal s ps r i = (atOrdinal s [] r i).map (mapBinding (rename ps)) := by
  unfold atOrdinal
  rw [source_action s ps]
  simp [applyRename,mapNames,mapBody,List.getElem?_map]
  cases (s.meaning []).2.2.2.2.2[r]? with
  | none => rfl
  | some val => cases val <;> simp

theorem ordinal_checked (src dst : Source)
    (h : (src.meaning ps == dst.meaning []) = true) (r i : Nat) :
    atOrdinal dst [] r i = (atOrdinal src [] r i).map (mapBinding (rename ps)) := by
  rw [← ordinal_action src r i ps]
  unfold atOrdinal
  change ((_ && (_ && (_ && (_ && (_ && _))))) = true) at h
  simp only [Bool.and_eq_true] at h
  have hb : (src.meaning ps).2.2.2.2.2 = (dst.meaning []).2.2.2.2.2 := eq_of_beq h.2.2.2.2.2
  rw [hb]
end Mixed
