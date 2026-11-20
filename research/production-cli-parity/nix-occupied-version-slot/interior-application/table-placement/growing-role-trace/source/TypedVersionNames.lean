import VersionNameLicense
import TypedAppend
import GrowRows
open Patchelf.Elf Patchelf.CLI
namespace FixedOrigin.Version
def fromTyped (tv : ValidElfFile) (path : ByteArray) (lo hi : Nat)
    (ordered : lo ≤ hi) (active : tv.dynstr.size ≠ 0) (inside : lo < tv.dynstr.size)
    (width : hi-lo < path.size)
    (bound : hi < tv.dynstr.bytes.size)
    (d : DynamicSection tv.dynstr) (present : tv.dynamic = some d) :
    KeptNames tv.dynstr.toTable (replacePathAt tv false path (some (lo,hi))).dynstr.toTable := by
  have size := (grow_frame tv.dynstr.bytes path lo hi ordered width).1
  have wf : (StringTable.mk (rewritePathRange tv.dynstr.bytes lo hi path)).WellFormed := by
    have original := tv.dynstr.wf
    rcases original with empty | ⟨nonempty,zero⟩
    · change tv.dynstr.bytes.size = 0 at empty; omega
    · right
      change 0 < tv.dynstr.bytes.size at nonempty
      refine ⟨by change 0 < (rewritePathRange tv.dynstr.bytes lo hi path).size; omega,?_⟩
      have last := (grow_frame tv.dynstr.bytes path lo hi ordered width).2
        (tv.dynstr.bytes.size-1) (Or.inr (by omega))
      rw [getElem?_pos _ _ (by omega),getElem?_pos _ _ (by omega)] at last
      have z : (rewritePathRange tv.dynstr.bytes lo hi path)[tv.dynstr.bytes.size-1]'(by omega) = 0 :=
        (Option.some.inj last).trans zero
      simpa only [size] using z
  have writer := GrowingNames.Transport.append_growth tv path lo hi active inside width wf size d present
  exact fromRewrite _ _ path lo hi ordered width writer.1
def elected (h : GrowRows.Source src e path) : Except String NameSource := do
  let some ((lo,hi),_) := GrowRows.selected src e h.v h.row path | throw "missing original rewrite license"
  let ⟨ordered⟩ ← ensure (lo ≤ hi) "reversed original path"
  let ⟨bound⟩ ← ensure (hi < h.v.dynstr.bytes.size) "source scrub reaches pool end"
  let ⟨big⟩ ← ensure (hi-lo < path.size) "fresh path fits original slot"
  match dEq : h.v.dynamic with
  | none => throw "missing original DYNAMIC"
  | some d =>
    have active : h.v.dynstr.size ≠ 0 := by change h.v.dynstr.bytes.size ≠ 0; omega
    have inside : lo < h.v.dynstr.size := by change lo < h.v.dynstr.bytes.size; omega
    let keep := fromTyped h.v path lo hi ordered active inside big bound d dEq
    let next := (replacePathAt h.v false path (some (lo,hi))).dynstr.toTable
    return fun old new => do
      let ⟨left⟩ ← ensure (old.bytes = h.v.dynstr.bytes) "independently elected old version pool"
      let ⟨right⟩ ← ensure (new.bytes = next.bytes) "projected pool lacks typed writer origin"
      have ext (a b : StringTable) (eq : a.bytes = b.bytes) : a = b := by cases a; cases b; simp_all
      return (by rw [ext old h.v.dynstr.toTable left,ext new next right]; exact keep)
end FixedOrigin.Version
#print axioms FixedOrigin.Version.fromTyped
