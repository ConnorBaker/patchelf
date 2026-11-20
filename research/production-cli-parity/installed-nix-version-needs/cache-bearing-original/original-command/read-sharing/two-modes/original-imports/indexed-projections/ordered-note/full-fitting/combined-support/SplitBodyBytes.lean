import Patchelf.Elf.FileTrailer
open Patchelf.Elf
namespace CacheFitImage
theorem splitBodyBytes (src : ByteArray) (e : ElfFile) :
    let body := (FileTrailer.split src e).body
    body.size ≤ src.size ∧ body = src.extract 0 body.size := by
  have clip (n : Nat) : src.extract 0 n = src.extract 0 (min n src.size) := by
    have h := @ByteArray.extract_zero_size (src.extract 0 n)
    rw [ByteArray.extract_extract,ByteArray.size_extract] at h
    simpa [Nat.min_left_comm,Nat.min_assoc] using h.symm
  unfold FileTrailer.split
  dsimp only [Id.run,Bind.bind,pure,Pure.pure]
  repeat' split
  all_goals simp [ByteArray.size_extract, Nat.min_le_right, clip]
  simpa only [Nat.min_self] using (@ByteArray.extract_zero_size src).symm
end CacheFitImage
