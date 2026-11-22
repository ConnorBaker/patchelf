import Patchelf.CLI.Flags
import GrowingWords
open Patchelf Elf CLI ClassView StoredNeeded
namespace TypedPlaced
attribute [local irreducible] FileTrailer.split
private theorem kept (src front : ByteArray) (e : ElfFile) :
    keepsPathSuffix src e (front++src.extract (FileTrailer.split src e).body.size src.size)=true := by
  unfold keepsPathSuffix
  let k := (FileTrailer.split src e).body.size
  change ((src.size-k ≤ (front++src.extract k src.size).size) && _) = true
  let bytes := src.extract k src.size
  have width : bytes.size=src.size-k := by simp [bytes,ByteArray.size_extract]
  change ((src.size-k ≤ (front++bytes).size) && (front++bytes).extract ((front++bytes).size-(src.size-k)) (front++bytes).size == bytes)=true
  rw [←width,ByteArray.size_append,Nat.add_sub_cancel]
  simp only [Nat.le_add_left,decide_true,Bool.true_and,ByteArray.extract_append_eq_right rfl rfl,beq_self_eq_true]

theorem cleanSuffix (src mid : ByteArray) (e : ElfFile) (writes : Words)
    (tail : ∃ front, mid=front++src.extract (FileTrailer.split src e).body.size src.size)
    (clear : ∀ w ∈ writes, w.1.pos+w.2.size≤mid.size-(src.size-(FileTrailer.split src e).body.size)) :
    keepsPathSuffix src e (emit mid writes) = true := by
  obtain ⟨front,rfl⟩ := tail
  let bytes := src.extract (FileTrailer.split src e).body.size src.size
  have width : bytes.size=src.size-(FileTrailer.split src e).body.size := by simp [bytes,ByteArray.size_extract]
  have fit : ∀ w ∈ writes, w.1.pos+w.2.size≤front.size := by
    intro w hw
    have h := clear w hw
    change w.1.pos+w.2.size ≤ (front++bytes).size-(src.size-(FileTrailer.split src e).body.size) at h
    rwa [←width,ByteArray.size_append,Nat.add_sub_cancel] at h
  rw [ImageEncoding.appendWords _ _ _ fit]
  exact kept .. 
end TypedPlaced
