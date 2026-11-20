import Patchelf.Elf.StoredRunpathStop
import Patchelf.Elf.ClassPathSlot
import Restore
open Patchelf.Elf Patchelf.Elf.ClassView
namespace Patchelf.Elf.ClassView.StoredRunpath
open StoredNeeded

theorem cell?_framed {s outer : Span} (mem : outer ∈ frame) (lo : outer.pos ≤ s.pos)
    (hi : s.pos+s.len ≤ outer.pos+outer.len) (val : scalarAt f src s = value) :
    (cell? src f ws frame s value).isSome := by
  unfold cell?
  rw [Option.orElse_eq_or,Option.isSome_or]
  apply Bool.or_eq_true_iff.mpr
  left
  apply List.findSome?_isSome_iff.mpr
  exact ⟨⟨outer,mem⟩,by simp,by simp [lo,hi,val]⟩

theorem cell?_written {s : Span} (mem : (s,bytes) ∈ ws) (len : bytes.size = s.len)
    (val : index f bytes = value) :
    (cell? src f ws frame s value).isSome := by
  unfold cell?
  rw [Option.orElse_eq_or,Option.isSome_or]
  apply Bool.or_eq_true_iff.mpr
  right
  apply List.findSome?_isSome_iff.mpr
  exact ⟨⟨(s,bytes),mem⟩,by simp,by simp [← len,val]⟩

theorem checked_prefix (h : Header) (rows : List Row)
    (room : rows.length < h.dyn.file.len / h.v.format.dynamic.size)
    (live : ∀ i : Fin rows.length, rows[i].1 ≠ 0)
    (tags : ∀ i : Fin rows.length, (cell? src h.v.format ws frame (h.field i .tag) rows[i].1).isSome)
    (values : ∀ i : Fin rows.length, (cell? src h.v.format ws frame (h.field i .value) rows[i].2).isSome)
    (stop : (cell? src h.v.format ws frame (h.field rows.length .tag) 0).isSome) :
    (prefix? src ws frame h rows).isSome := by
  cases eq : cell? src h.v.format ws frame (h.field rows.length .tag) 0 with
  | none => simp [eq] at stop
  | some _ => simp only [prefix?,dif_pos room,dif_pos live,dif_pos tags,dif_pos values]; split <;> simp_all

end Patchelf.Elf.ClassView.StoredRunpath
