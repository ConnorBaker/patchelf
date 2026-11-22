import Patchelf.Elf.EvacuatedPool
import Scalar
open Patchelf.Elf ClassView Patchelf.Research.ClassWrites
namespace TailPlacement

/-- The actual evacuation succeeds from independent source geometry and an
encodable header coordinate. Its old absolute suffix and new EOF suffix agree. -/
theorem evacuateFromSource (src : ByteArray) (v : View) (body : Nat)
    (free : (v.sht.within src.size && v.sht.pos+v.sht.len==body && v.exclusive v.sht &&
      ![v.ehdr,v.pht].any (·.overlaps v.sht) && !v.segments.any (fun s => s.file.overlaps v.sht)) = true)
    (fits : Fits v.format.header 0 src.size .shoff (Layout.roundUp src.size v.format.word)) :
    ∃ out, evacuate src v body = .ok out ∧ out.extract body src.size = src.extract body src.size ∧
      out.extract (out.size-(src.extract body src.size).size) out.size = src.extract body src.size := by
  obtain ⟨hdr,put,size,_⟩ := scalarFrame v.format _ _ _ _ _ fits
  have within : v.sht.pos+v.sht.len ≤ src.size := by simp [Span.within] at free; grind
  have endAt : v.sht.pos+v.sht.len = body := by simp at free; grind
  let zeros := fun n => ByteArray.mk (Array.replicate n 0)
  let headBytes := hdr.extract 0 v.sht.pos ++ zeros v.sht.len
  let tail := src.extract body src.size
  let extra := zeros (Layout.roundUp src.size v.format.word-src.size) ++ v.sht.bytes src
  have z (n : Nat) : (zeros n).size=n := Array.size_replicate
  have p : headBytes.size=body := by
    simp only [headBytes,ByteArray.size_append,ByteArray.size_extract,size,z]
    omega
  have t : body+tail.size=src.size := by simp [tail]; omega
  refine ⟨(headBytes ++ tail) ++ extra ++ tail,?_,?_,?_⟩
  · simp only [evacuate,need,free,if_true,pure_bind,put]; rfl
  · have l {a b : ByteArray} (h : src.size ≤ a.size) :
        (a++b).extract body src.size = a.extract body src.size := by
      rw [ByteArray.extract_append]
      simp [Nat.sub_eq_zero_of_le h,Nat.sub_eq_zero_of_le (show body ≤ a.size by omega)]
    rw [l (by simp [p]; omega),l (by simp [p]; omega)]
    exact ByteArray.extract_append_eq_right p.symm (by omega)
  · exact ByteArray.extract_append_eq_right (by change _ - tail.size = _; simp only [ByteArray.size_append,Nat.add_sub_cancel]) (by simp)
end TailPlacement
