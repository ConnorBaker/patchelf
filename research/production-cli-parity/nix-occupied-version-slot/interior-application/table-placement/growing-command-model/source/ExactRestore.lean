import GapModel
import FilledWindow
open Patchelf.Elf Encoder FileTrailer
namespace FixedOrigin

def sourceFill (src : ByteArray) (t : ElfFile) (r : Interval) :=
  src.copySlice r.start (encodeBody t) r.start (r.stop-r.start)

theorem GapResources.exactRestore (q : GapResources src e t r) :
    restore src e (split src e) (encodeBody t) = .ok (sourceFill src t r) ∧
    (sourceFill src t r).size = encodedFileSize t ∧
    (sourceFill src t r).extract r.start r.stop = src.extract r.start r.stop := by
  obtain ⟨out,restored,fit,window,shape⟩ := q.reopens
  have stop := Nat.add_sub_of_le q.ordered
  have srcFit : r.start+(r.stop-r.start) ≤ src.size := by rw [stop]; exact q.oldFit
  have room : r.start+(r.stop-r.start) ≤ (encodeBody t).size := by rw [stop,encodeBody_size_eq]; exact q.clear.1
  have eq : out = sourceFill src t r := by
    rcases shape with rfl | rfl
    · have lo : r.stop-r.start ≤ src.size-r.start := Nat.sub_le_sub_right q.oldFit _
      unfold sourceFill
      rw [ByteArray.copySlice_eq_append,ByteArray.size_data,ByteArray.size_data,Nat.min_eq_left lo,stop,← window]
      simp only [ByteArray.extract_append_extract,Nat.zero_min,Nat.max_eq_right q.ordered,Nat.max_eq_right fit,
        ByteArray.extract_zero_size]
    · rfl
  exact ⟨eq ▸ restored,(fill_size srcFit room).trans (encodeBody_size_eq t),eq ▸ window⟩
end FixedOrigin
#print axioms FixedOrigin.GapResources.exactRestore
