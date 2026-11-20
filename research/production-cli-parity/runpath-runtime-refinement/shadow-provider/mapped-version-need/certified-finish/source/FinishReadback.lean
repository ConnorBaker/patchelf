import VersionGuards
import LinkedRequirements
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.Elf.NeededReplacement
namespace VersionWord

theorem changed {w : Span × ByteArray} (h : Licensed bs ws frames) (mem : w ∈ ws)
    (different : w.1.bytes bs ≠ w.2) : emit bs ws ≠ bs := by
  intro eq
  apply different
  rw [← eq]
  exact emit_word h mem

theorem final_names
    (vsrc : view src = .ok s) (is386 : s.linuxI386 src = true)
    (original : s.stringRoles src = .ok ss) (vdst : view dst = .ok d)
    (finalRows : d.stringRoles dst = .ok ds)
    (names : (ds == ss.map (fun rs => rs.map (fun (t,n) =>
      (t,if t == 1 then (pairs.reverse.lookup n).getD n else n)))) = true)
    (versioned : MappedRequirements.check src dst pairs = .ok ()) :
    checkForeignNames src dst pairs = .ok () := by
  simp only [checkForeignNames,vsrc,is386,original,vdst,finalRows,Bind.bind,Except.bind,
    ↓reduceIte,names]
  exact versioned

theorem finish_repair (refused : checkForeignNames src candidate pairs = .error why)
    (repaired : MappedRequirements.repair src candidate pairs = .ok dst)
    (changed : (dst == candidate) = false) (original : interpret candidate = .ok observed)
    (linked : interpret dst = interpret candidate) (operands : retainForeignOperands src dst = .ok ())
    (names : checkForeignNames src dst pairs = .ok ()) :
    finishForeign src candidate pairs = .ok dst := by
  simp [finishForeign,refused,repaired,changed,original,checkObservation,linked,operands,names,
    Bind.bind,Except.bind,pure,Except.pure]

end VersionWord
