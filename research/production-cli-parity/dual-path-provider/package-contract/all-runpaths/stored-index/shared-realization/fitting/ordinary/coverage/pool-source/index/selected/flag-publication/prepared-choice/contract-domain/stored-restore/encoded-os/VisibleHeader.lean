import LayoutWindow
import TableProjection
open Patchelf.Elf Encoder Writer Reader ClassView
namespace LayoutOS

abbrev piece (ws : Writes) (off : Nat) (b : ByteArray) : Writes := (off,b)::ws
def bodies (t : ElfFile) : Writes := t.sections.foldl (sectionWrite piece) []
def head (t : ElfFile) := t.header.write
def programs (t : ElfFile) := writeArray ProgramHeader.write t.phdrs
def sections (t : ElfFile) := writeArray SectionHeader.write (t.sections.map toShdr)

theorem writes_parts (t : ElfFile) : writes t = bodies t ++
    [(t.header.shoff.val,sections t),(t.header.phoff.val,programs t),(0,head t)] := by
  let hs := headerWrites t piece []
  have eq := Array.foldl_hom (fun ps : Writes => ps ++ hs) (xs:=t.sections) (init:=[])
    (g₁:=sectionWrite piece) (g₂:=sectionWrite piece) (by
      intro a s
      unfold sectionWrite
      split <;> rfl)
  exact eq

def Visible (capacity start : Nat) (payload : ByteArray) (later : Writes) :=
  start + payload.size ≤ capacity ∧ ∀ w ∈ later,
    w.2.size=0 ∨ w.1+w.2.size≤start ∨ start+payload.size≤w.1
instance : Decidable (Visible capacity start payload later) := by unfold Visible; infer_instance

private theorem hidden (above : Writes) (lo hi n cap : Nat) (old : UInt8)
    (inside : lo≤n ∧ n<hi)
    (h : ∀ w ∈ above, w.2.size=0 ∨ w.1+w.2.size≤lo ∨ hi≤w.1) :
    above.foldr (fun (off,b) prev => spliceByte cap n prev off b) old = old := by
  induction above with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨off,b⟩ := w
    have next := h (off,b) (by simp)
    dsimp only at next
    dsimp only [List.foldr_cons]
    rw [ih (fun w mem => h w (by simp [mem]))]
    unfold spliceByte
    rw [if_neg (by omega)]

theorem visible_window (before later : Writes) (vis : Visible cap pos b later) :
    window cap (later++(pos,b)::before) pos (pos+b.size) = b := by
  rcases vis with ⟨fit,free⟩
  apply ByteArray.ext_getElem
  · change (Array.ofFn _).size = b.size
    rw [Array.size_ofFn,Nat.min_eq_left fit,Nat.add_sub_cancel_left]
  · intro i _ hi
    simp only [window,ByteArray.getElem_eq_getElem_data,Array.getElem_ofFn,atByte,List.foldr_append]
    rw [hidden later pos (pos+b.size) (pos+i) cap _ ⟨by omega,by omega⟩ free]
    simp [spliceByte,fit,show pos+i<pos+b.size by omega,readU8,hi]
    rfl

abbrev properties (t : ElfFile) :=
  let cap := encodedFileSize t
  let sw := bodies t
  Visible cap t.header.shoff.val (sections t) sw ∧
  Visible cap t.header.phoff.val (programs t) (sw ++ [(t.header.shoff.val,sections t)]) ∧
  Visible cap 0 (head t) (sw ++ [(t.header.shoff.val,sections t),(t.header.phoff.val,programs t)])

theorem typedWindows (t : ElfFile) (g : properties t) :
    (encodeBody t).extract 0 64 = head t ∧
    (encodeBody t).extract t.header.phoff.val (t.header.phoff.val+t.phdrs.size*Layout.phdrSize) = programs t ∧
    (encodeBody t).extract t.header.shoff.val (t.header.shoff.val+t.sections.size*Layout.shdrSize) = sections t := by
  obtain ⟨s,p,h⟩ := g
  simp only [extract_eq,writes_parts]
  refine ⟨?_,?_,?_⟩
  · simpa only [List.append_assoc,List.cons_append,List.nil_append,head,ElfHeader.write_size,Nat.zero_add,
      Layout.ehdrSize] using visible_window [] _ h
  · simpa only [List.append_assoc,List.cons_append,List.nil_append,programs,writeArray_ProgramHeader_size]
      using visible_window [(0,head t)] _ p
  · simpa only [sections,writeArray_SectionHeader_size,Array.size_map] using
      visible_window [(t.header.phoff.val,programs t),(0,head t)] _ s

end LayoutOS
