import Patchelf.Elf.Encoder
open Patchelf.Elf Encoder Reader
namespace LayoutOS

/-- Later ELF writes precede earlier writes in this projection. The writer's
    own payloads are shared across every byte requested from this layout. -/
abbrev Writes := List (Nat × ByteArray)
def writes (t : ElfFile) : Writes := encodingWrites t (fun ws off b => (off,b) :: ws) []
def atByte (capacity pos : Nat) (ws : Writes) : UInt8 :=
  ws.foldr (fun (off,b) prev => spliceByte capacity pos prev off b) 0

private theorem writesMap (e : ElfFile) (φ : α → β) (u : α → Nat → ByteArray → α)
    (v : β → Nat → ByteArray → β) (a : α) (eq : ∀ a i bs, φ (u a i bs) = v (φ a) i bs) :
    φ (encodingWrites e u a) = encodingWrites e v (φ a) := by
  unfold encodingWrites
  rw [←Array.foldl_hom φ (g₁:=sectionWrite u) (g₂:=sectionWrite v)]
  · simp only [headerWrites,eq]
  · intro z s
    unfold sectionWrite
    split <;> simp only [eq]

theorem atByte_eq (t : ElfFile) (pos : Nat) :
    readU8 (encodeBody t) pos = atByte (encodedFileSize t) pos (writes t) := by
  rw [readU8_encodeBody]
  exact (writesMap t (atByte (encodedFileSize t) pos) (fun (ws : Writes) off b => (off,b)::ws)
    (spliceByte (encodedFileSize t) pos) [] (fun _ _ _ => rfl)).symm

def window (size : Nat) (ws : Writes) (lo hi : Nat) : ByteArray :=
  ⟨Array.ofFn (n:=min hi size-lo) fun i => atByte size (lo+i) ws⟩

theorem extract_eq (t : ElfFile) (lo hi : Nat) :
    (encodeBody t).extract lo hi = window (encodedFileSize t) (writes t) lo hi := by
  apply ByteArray.ext_getElem
  · rw [ByteArray.size_extract,encodeBody_size_eq]
    exact (Array.size_ofFn ..).symm
  · intro i ib _
    have fit : lo+i < encodedFileSize t := by
      simp only [ByteArray.size_extract,encodeBody_size_eq] at ib; omega
    have r := atByte_eq t (lo+i)
    unfold readU8 at r
    rw [dif_pos (by simpa only [encodeBody_size_eq] using fit)] at r
    rw [ByteArray.getElem_extract,r]
    simp only [window,ByteArray.getElem_eq_getElem_data,Array.getElem_ofFn]

end LayoutOS
