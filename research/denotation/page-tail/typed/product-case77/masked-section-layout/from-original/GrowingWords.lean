import EncodingImage
import Patchelf.Elf.FileTrailer
open Patchelf Elf ClassView StoredNeeded Encoder
namespace ImageEncoding
private theorem copyPrefix (base tail data : ByteArray) (p : Nat) (fit : p+data.size≤base.size) :
    oneCopy (base++tail) p data = oneCopy base p data ++ tail := by
  have a := show data.size ≤ base.size-p by omega
  have b := show data.size ≤ (base++tail).size-p by simp only [ByteArray.size_append];omega
  simp only [oneCopy,Nat.min_eq_left a,Nat.min_eq_left b,ByteArray.copySlice_eq_append]
  simp [ByteArray.extract_append,ByteArray.append_assoc,
    Nat.sub_eq_zero_of_le (show p≤base.size by omega),Nat.sub_eq_zero_of_le fit]
  apply ByteArray.ext_getElem <;> simp [ByteArray.size_extract,ByteArray.getElem_extract]

theorem appendWords (ws : Words) (base tail : ByteArray) (fit : ∀ w ∈ ws, w.1.pos+w.2.size≤base.size) :
    emit (base++tail) ws = emit base ws ++ tail := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change oneCopy (emit (base++tail) ws) w.1.pos w.2 = oneCopy (emit base ws) w.1.pos w.2 ++ tail
    rw [ih (fun x h => fit x (by simp [h]))]
    exact copyPrefix _ _ _ _ (by simpa only [emit_size] using fit w (by simp))

theorem inRange (e : ElfFile) : ∀ w ∈ assignments e, w.1.pos+w.2.size ≤ encodedFileSize e := by
  intro w hw
  obtain ⟨⟨p,b⟩,_,m⟩ := List.mem_filterMap.mp hw
  dsimp only at m
  split at m
  · cases m; assumption
  · cases m

theorem moveByte (src raw : ByteArray) (r : FileTrailer.Interval) (fit : r.start ≤ r.stop ∧ r.stop≤src.size ∧ r.stop≤raw.size) :
    src.copySlice r.start raw r.start (r.stop-r.start) =
      oneCopy raw r.start (src.extract r.start r.stop) := by
  have size : (src.extract r.start r.stop).size = r.stop-r.start := by simp [ByteArray.size_extract,Nat.min_eq_left fit.2.1]
  simp [oneCopy,size,ByteArray.copySlice_eq_append,Nat.min_eq_left (by omega : r.stop-r.start≤raw.size-r.start),
    show r.start+(r.stop-r.start)=r.stop by omega,Nat.min_eq_left fit.2.1,
    Nat.min_eq_left (by omega : r.stop-r.start ≤ src.size-r.start),
    ByteArray.extract_zero_size (b := src.extract r.start r.stop) |> (size ▸ ·)]
end ImageEncoding
