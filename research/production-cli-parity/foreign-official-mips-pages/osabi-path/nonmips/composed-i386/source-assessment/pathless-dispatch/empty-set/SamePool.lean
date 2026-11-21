import HeaderOnly
import LinkedMeaning
import WindowCache
open Patchelf Elf ClassView StoredNeeded I386Image I386Insertion
namespace PoolAppend.Empty
def oldPool (src : ByteArray) (code : UInt8) (f : Format) (s : ClassView.Section)
    (fit : s.file.pos+s.file.len≤src.size) : Model :=
  let h := I386Image.header src code f
  {h with move := {h.move with file:=s.file,payload:=ModeVersions.assignedWindow src h.ws s.file fit}}

private theorem put_back (b : ByteArray) (s : Span) (fit : s.pos+s.len≤b.size) :
    (s.bytes b).copySlice 0 b s.pos s.len=b := by
  have len : (s.bytes b).size=s.len := by simp [Span.bytes,ByteArray.size_extract,Nat.min_eq_left fit]
  rw [ByteArray.copySlice_eq_append]
  have self : (s.bytes b).extract 0 (0+s.len)=s.bytes b := by rw [Nat.zero_add,←len,ByteArray.extract_zero_size]
  rw [self]
  have dataLen : (s.bytes b).data.size=s.len := len
  simp only [dataLen,Nat.sub_zero,Nat.min_self]
  change b.extract 0 s.pos ++ b.extract s.pos (s.pos+s.len) ++ b.extract (s.pos+s.len) b.size=b
  rw [ByteArray.extract_append_extract,Nat.zero_min,Nat.max_eq_right (by omega : s.pos≤s.pos+s.len),
    ByteArray.extract_append_extract,Nat.zero_min,Nat.max_eq_right fit]
  exact ByteArray.extract_zero_size

theorem oldPool_out (src : ByteArray) (code : UInt8) (f : Format) (s : ClassView.Section)
    (fit : s.file.pos+s.file.len≤src.size) (has : 7<src.size) :
    (oldPool src code f s fit).out=src.set! 7 code := by
  let h := I386Image.header src code f
  have wire := ModeVersions.window_eq src h.ws s.file fit
  rw [←singleton_set src 7 code has]
  change installMoves (emit src h.ws) src.size 0 #[_] = emit src h.ws
  change (ModeVersions.assignedWindow src h.ws s.file fit).copySlice 0 (emit src h.ws) s.file.pos s.file.len=_
  rw [←wire]
  exact put_back _ _ (by simpa only [emit_size] using fit)
end PoolAppend.Empty
