import Tables
import Reached
open Patchelf Elf ClassView Fields
namespace Fields.Columns
abbrev called (bs : ByteArray) (name : String) (s : ClassView.Section) :=
  (StringTable.mk bs).lookup s.name == some name.toUTF8

theorem first (old fresh : Array ClassView.Section) (bs : ByteArray) (name : String) (i : Nat)
    (election : old.findIdx? (called bs name)=some i) (count : fresh.size=old.size)
    (names : ∀ j : Fin old.size, (fresh[j.val]'(Nat.lt_of_lt_of_eq j.isLt count.symm)).name=old[j].name)
    (ord : fresh[i]?=some selected) : fresh.find? (called bs name)=some selected := by
  obtain ⟨j,found,earlier⟩ := Array.findIdx?_eq_some_iff_getElem.mp election
  have here : i<fresh.size := count ▸ j
  have pick : fresh[i]=selected := by simpa [here] using ord
  apply Array.find?_eq_some_iff_getElem.mpr
  refine ⟨?_,i,here,pick,?_⟩
  · rw [←pick]
    change (StringTable.mk bs).lookup fresh[i].name == some name.toUTF8 
    rw [names ⟨i,j⟩]; exact found
  · intro k bound
    have neq := earlier k bound
    have same := names ⟨k,Nat.lt_trans bound j⟩
    change (!( (StringTable.mk bs).lookup fresh[k].name == some name.toUTF8))=true
    rw [same]
    simpa only [Bool.not_eq_true'] using Bool.eq_false_iff.mpr neq

structure NameSource (v : View) (p : PlacementImage) (m : Move) (es : List Assignment) (old : Span) : Prop where
  original : ∃ n, v.sections[v.names]?=some n ∧ n.kind=3 ∧ n.file=old
  count : (projected v p es).sections.size=v.sections.size
  unchanged : ∀ j : Fin v.sections.size, ((projected v p es).sections[j.val]'(Nat.lt_of_lt_of_eq j.isLt count.symm)).name=v.sections[j].name
  library : ∃ n, (projected v p es).sections[(projected v p es).names]?=some n ∧ n.kind=3 ∧ n.file=Surfaced p old
  stable : Frame p m es old

theorem named_at (v : View) (p : PlacementImage) (m : Move) (es : List Assignment)
    (hp : Profile p m es) (g : Geometry v p m es) (em : p.emit=.ok out) (old : Span)
    (h : NameSource v p m es old) (name : String) (i : Nat)
    (elected : v.sections.findIdx? (called (old.bytes p.staged) name)=some i)
    (ordinal : (projected v p es).sections[i]?=some selected) :
    (do (← view out).section out name)=.ok selected := by
  obtain ⟨n,ns,owner,location⟩ := h.library
  exact named _ _ _ _ hp g em _ n _ _ ns owner location h.stable
    (first _ _ _ _ i elected h.count h.unchanged ordinal)

end Fields.Columns
