import Elected
import MipsRowScan
open Patchelf.Elf Patchelf.Elf.ClassView
namespace FirstStage

def rowWords (f : Format) (payload : ByteArray) (i : Nat) : Nat × Nat :=
  let u := f.field payload f.dynamic (i*f.dynamic.size)
  (u .tag,u .value)

theorem activeRows (f : Format) (b payload : ByteArray) (span : Span) (n : Nat)
    (inside : span.within b.size) (exactWindow : span.bytes b = payload)
    (whole : span.len % f.dynamic.size = 0) (room : n < span.len / f.dynamic.size)
    (active : ∀ i < n, (rowWords f payload i).1 ≠ 0) (stop : (rowWords f payload n).1 = 0) :
    f.rows b span = .ok (Array.ofFn fun i : Fin n => rowWords f payload i) := by
  have row (i : Nat) (le : i ≤ n) (slot : Slot) :
      f.field b f.dynamic (span.pos+i*f.dynamic.size) slot =
        f.field payload f.dynamic (i*f.dynamic.size) slot := by
    have enough : (i+1)*f.dynamic.size ≤ span.len := by
      exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega : i+1 ≤ span.len/f.dynamic.size)) (Nat.div_mul_le_self _ _)
    rw [fieldExtract _ _ _ _ _ _ _ (by simpa [Nat.succ_mul] using enough)]
    exact congrArg (fun bytes => f.field bytes f.dynamic (i*f.dynamic.size) slot) exactWindow
  apply CompactProof.decode_rows _ _ _ _ inside whole (by simpa using room)
  · intro i
    have range : i.val < n := by simpa using i.isLt
    simpa only [Fin.getElem_fin,Array.getElem_ofFn] using
      And.intro (active i.val range) (And.intro (row i.val (by omega) .tag) (row i.val (by omega) .value))
  · simpa only [Array.size_ofFn] using (row n (by omega) .tag).trans stop
end FirstStage
#print axioms FirstStage.activeRows
