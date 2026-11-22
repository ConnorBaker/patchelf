import PoolWords
import Patchelf.Elf.PrivateNeededSpelling
open Patchelf Elf ClassView StoredNeeded NeededSpelling
namespace NeededSpellingProof
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

/-- A feasible index need not be the first permitted index. The interpretation
    follows the actual first choice returned by the executable constructor. -/
theorem chosen (o : Offer) (src : ByteArray)
    (origin : o.site.runtime.bytes = o.runtime.bytes src)
    (visible : (StringTable.findNullFrom o.names.2 0 0).getD o.names.2 = o.names.2)
    (hi : o.site.codes.find? (o.permits src) = some i) :
    let ws := o.writes i
         let dst := emit src ws
         let target : Site := ⟨o.site.version, o.site.word, ⟨o.runtime.bytes dst⟩, ⟨o.linked.bytes dst⟩⟩
         construct src o = .ok dst ∧
           decode o.format target (o.site.word.bytes dst) = .ok (o.site.version, o.names) ∧
           Licensed src ws (o.protected i) := by
  have member := List.mem_of_find?_eq_some hi
  have allowed := List.find?_some hi
  simp only [Offer.permits,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at allowed
  obtain ⟨⟨⟨rt,room⟩,_⟩,lic⟩ := allowed
  have stored : (StringTable.mk (o.runtime.bytes src)).lookup i = some o.names.1 := by
    rw [← origin]
    exact rt
  have fit : i < 256 ^ o.site.word.len := by
    simp only [Site.codes,List.mem_range] at member
    omega
  refine ⟨by simp [construct,hi,pure,Except.pure],?_,lic⟩
  apply decodeWritten lic o.format o.site.word o.runtime o.linked o.site.version i o.names.1 o.names.2
    stored (by simp [Offer.protected,window]) room (by simp [Offer.writes,window]) fit
    (by simp [Offer.writes]) visible

theorem realizes (o : Offer) (src : ByteArray)
    (origin : o.site.runtime.bytes = o.runtime.bytes src)
    (visible : (StringTable.findNullFrom o.names.2 0 0).getD o.names.2 = o.names.2)
    (available : ∃ j ∈ o.site.codes, o.permits src j) :
    ∃ i, construct src o = .ok (emit src (o.writes i)) ∧ Licensed src (o.writes i) (o.protected i) := by
  obtain ⟨i,h⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr available)
  have result := chosen o src origin visible h
  exact ⟨i,result.1,result.2.2⟩

end NeededSpellingProof
