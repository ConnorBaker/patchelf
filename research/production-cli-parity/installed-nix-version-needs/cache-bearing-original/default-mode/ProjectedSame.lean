import SameSlotSource
import FittingConversion
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI StoredNeeded
open ResolutionCache.Projection
namespace OriginalComparison
open Patchelf.Research
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
def sameFrom (src : ByteArray) (ws : Words) (valid : Licensed src ws []) (s : Source opts (emit src ws) text e) : Except String (SameSlot s) := do
  let ⟨first⟩ ← Soname.demand ((e.dynstr.any (·.bytes.isEmpty) ||
    (e.dynamic.getD #[]).any (fun row => row.tag == .strsz && row.value == 0)) = false) "first path profile"
  let ⟨single⟩ ← Soname.demand ((e.dynamic.getD #[]).filter (·.isRpathish) = #[s.row]) "single same-mode path"
  let ⟨mode⟩ ← Soname.demand (s.row.tag = (if opts.forceRpath then .rpath else .runpath)) "different selected mode"
  let ⟨changed⟩ ← Soname.demand ((s.old == text) = false) "unchanged same-mode spelling"
  let ⟨dynamic⟩ ← Soname.demand (s.v.dynamic.isSome = true) "missing typed dynamic rows"
  let ⟨fits⟩ ← Soname.demand (text.size ≤ s.slot.stop) "same-mode slot capacity"
  let ⟨tags⟩ ← Soname.demand (s.slot.tags = [if opts.forceRpath then 15 else 29]) "different role mode"
  match schedule : s.words with
  | [] => throw "missing source pool assignment"
  | (span,patch)::tail =>
    let ⟨head⟩ ← Soname.demand (span.pos = s.slot.span.pos ∧ span.len = s.slot.span.len ∧ patch = s.slot.bytes)
      "different source pool assignment"
    let ⟨old⟩ ← Soname.demand ((tail.all fun w => w.2 == window src ws w.1) = true) "changed ancillary assignment"
    have spanEq : span = s.slot.span := by
      have a := head.1; have b := head.2.1
      cases span
      cases hs : s.slot.span
      simp only [hs] at a b
      cases a
      cases b
      rfl
    return ⟨first,single,mode,changed,dynamic,fits,tags,tail,by rw [schedule,spanEq,head.2.2],
      fun w hw => (beq_iff_eq.mp ((List.all_eq_true.mp old) w hw)).trans (window_eq valid w.1).symm⟩

end OriginalComparison
