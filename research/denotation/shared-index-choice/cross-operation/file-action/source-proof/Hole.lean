import CaseRestore
import BarePublication
open Patchelf Elf CLI ClassView StoredNeeded FileTrailer
namespace EnrolledFile
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

theorem hole (src : ByteArray) (ws : Words) (pe po : ParsedElf) (r : Interval)
    (opened : parse (emit src ws)=.ok po)
    (same : ownership (emit src ws) po.elf=ownership src pe.elf)
    (body : (split src pe.elf).body=src)
    (one : (split src pe.elf).holes.filter (hasData src)=#[r])
    (bound : (ownership src pe.elf).stop≤src.size)
    (free : (ownership src pe.elf).ranges.any (fun z => r.start<z.stop && z.start<r.stop)=false)
    (order : r.start≤r.stop) (fit : r.stop≤src.size)
    (license : Licensed src ws [⟨r.start,r.stop-r.start⟩])
    (changed : emit src ws ≠ src) :
    FileTrailer.restore src pe.elf (split src pe.elf) (emit src ws)=.ok (emit src ws) := by
  have size : (emit src ws).size=src.size := emit_size
  have extract := emit_read license List.mem_cons_self
  change (emit src ws).extract r.start (r.start+(r.stop-r.start))=src.extract r.start (r.start+(r.stop-r.start)) at extract
  rw [Nat.add_sub_of_le order] at extract
  have fit' : r.stop≤(emit src ws).size := size ▸ fit
  have fixed := CaseRestore.fixed (old := pe.elf) (by simpa [body] using changed) opened
    (by simpa only [same,size] using bound) one (by simpa only [same] using free)
    order fit' (by rw [body]; exact Nat.le_refl _) (Or.inl extract.symm)
  simpa [CaseRestore.equalCopy _ _ r order fit' extract.symm,body] using fixed

theorem restoreIO {pe : ParsedElf} (a : FlagArgs) (opts : Options) (changed : out ≠ src)
    (restored : FileTrailer.restore src pe.elf (split src pe.elf) out=.ok out) :
    restorePathOutput a opts src pe.elf (split src pe.elf) out = pure out := by
  have ne : (out==src)=false := by simpa using changed
  have len : ¬out.size>out.size+(src.size-(split src pe.elf).body.size) := by omega
  simp only [restorePathOutput,ne,Bool.false_eq_true,if_false,restored]
  change (if out.size > out.size + (src.size - (split src pe.elf).body.size) then _ else (pure out : IO ByteArray)) = _
  rw [if_neg len]
end EnrolledFile
