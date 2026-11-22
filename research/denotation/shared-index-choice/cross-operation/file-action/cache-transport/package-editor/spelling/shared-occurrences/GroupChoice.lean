import Patchelf.Elf.PrivateNeededSpelling
import PoolWords
open Patchelf Elf ClassView StoredNeeded NeededSpelling NeededSpellingProof
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

theorem fieldsRead (o : NeededSpelling.Offer) (src : ByteArray)
    (origin : o.site.runtime.bytes = o.runtime.bytes src)
    (visible : (StringTable.findNullFrom o.names.2 0 0).getD o.names.2 = o.names.2)
    (width : ∀ s ∈ o.otherWords, s.len = o.site.word.len)
    (hi : o.site.codes.find? (o.permits src) = some i) :
    let ws := o.writes i
    let dst := emit src ws
    construct src o = .ok dst ∧ ∀ word ∈ o.site.word :: o.otherWords,
      let s : Site := ⟨false, word, ⟨o.runtime.bytes dst⟩, ⟨o.linked.bytes dst⟩⟩
      decode o.format s (word.bytes dst) = .ok (false, o.names) := by
  dsimp only
  have allowed := List.find?_some hi
  simp only [NeededSpelling.Offer.permits,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at allowed
  obtain ⟨⟨⟨rt,room⟩,_⟩,license⟩ := allowed
  have selected : (StringTable.mk (o.runtime.bytes src)).lookup i = some o.names.1 := by
    rw [← origin]; exact rt
  have member := List.mem_of_find?_eq_some hi
  simp only [Site.codes,List.mem_range] at member
  refine ⟨by simp [construct,hi,pure,Except.pure],?_⟩
  intro word hw
  have size : word.len=o.site.word.len := (List.mem_cons.mp hw).elim (fun h => congrArg Span.len h) (width word)
  apply decodeWritten license o.format word o.runtime o.linked false i o.names.1 o.names.2 selected
    (by simp [NeededSpelling.Offer.protected,window]) room (by simp [NeededSpelling.Offer.writes,window])
    (by rw [size]; omega) (List.mem_append_left _ (List.mem_map.mpr ⟨word,hw,rfl⟩)) visible
