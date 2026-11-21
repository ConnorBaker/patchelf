import Patchelf.Elf.StoredNeeded
open Patchelf Elf ClassView StoredNeeded

theorem StoredNeeded.emit_singleton_byte (src : ByteArray) (i : Nat) (c : UInt8) (fit : i<src.size) :
    emit src [(⟨i,1⟩,⟨#[c]⟩)] = src.set! i c := by
  apply ByteArray.ext
  change i < src.data.size at fit
  simp [emit,oneCopy,ByteArray.copySlice_eq_append,← ByteArray.size_data,
    ByteArray.set!,Array.setIfInBounds,fit,Nat.min_eq_left (show 1≤src.data.size-i by omega),
    Array.set_eq_push_extract_append_extract]
