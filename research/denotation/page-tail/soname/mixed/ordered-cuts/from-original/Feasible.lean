import Unforced
open Patchelf Elf ClassView Encoder Writer CLI MappedPathSet
namespace OriginalField
def choose (i n : Nat) (p : Nat → Bool) := if p i then some i else (List.range n).find? p
def winner (i n : Nat) (p : Nat → Bool) (original : i≤n) (hit : ((List.range n).find? p).isSome) :
    {k // choose i n p=some k ∧ k≤n ∧ p k=true} := by
  if h : p i then exact ⟨i,by simp [choose,h],original,h⟩ else
    let k := ((List.range n).find? p).get hit
    have eq : (List.range n).find? p=some k := (Option.some_get hit).symm
    exact ⟨k,by simp [choose,h,eq], Nat.le_of_lt (List.mem_range.mp (List.mem_of_find?_eq_some eq)), List.find?_some eq⟩

theorem observed (image : ElfFile) (d : Fin image.sections.size) (keep : Array DynEntry) (row : DynEntry)
    (cut : Nat) (src : ByteArray) (area : Span) (reads : List Span) (legal : cut≤keep.size)
    (content : image.sections[d.val].content=.dynamic (keep.insertIdxIfInBounds cut row))
    (offset : image.sections[d.val].offset.val=area.pos) (clear : CutRead.laterClear image d)
    (size : area.len≤(keep.size+1)*16) (good : agrees src area reads keep row cut=true) :
    ∀ r ∈ reads, ∀ n<r.len, r.pos+n<area.len →
      (encodeBody image)[area.pos+(r.pos+n)]?=src[area.pos+(r.pos+n)]? := by
  intro r hr n hn valid
  let p := r.pos+n
  have maxRow : p/16≤keep.size := by dsimp [p];omega
  have atLane := CutRead.encoded_cut image d keep row cut (p/16) (p%16) legal maxRow
    (by change p%16<16;omega) content clear
  have exactPos : p/16*Layout.dynEntrySize+p%16=p := by change p/16*16+p%16=p;omega
  rw [offset,exactPos] at atLane
  have original := List.all_eq_true.mp (List.all_eq_true.mp good r hr) n (List.mem_range.mpr hn)
  exact atLane.trans (eq_of_beq original)
end OriginalField
