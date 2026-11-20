import VersionPoolOrigin
import TypedVersionNames
open Patchelf.Elf ClassView
namespace FixedOrigin.Version
def typedNames (h : GrowRows.Source src e path) :
    Except String (KeptNames h.v.dynstr.toTable (editedPool h)) := do
  match hs : GrowRows.selected src e h.v h.row path with
  | none => throw "missing original rewrite license"
  | some ((lo,hi),_) =>
    let ⟨ordered⟩ ← ensure (lo ≤ hi) "reversed original path"
    let ⟨bound⟩ ← ensure (hi < h.v.dynstr.bytes.size) "source scrub reaches pool end"
    let ⟨big⟩ ← ensure (hi-lo < path.size) "request fits original slot"
    match dEq : h.v.dynamic with
    | none => throw "missing original DYNAMIC"
    | some d =>
      have active : h.v.dynstr.size ≠ 0 := by change h.v.dynstr.bytes.size ≠ 0; omega
      have inside : lo < h.v.dynstr.size := by change lo < h.v.dynstr.bytes.size; omega
      let k := fromTyped h.v path lo hi ordered active inside big bound d dEq
      return (by simpa only [editedPool,hs,Option.map_some] using k)

def oldPool (keep : KeptNames old new) (bytes : ByteArray) : Except String (KeptNames ⟨bytes⟩ new) := do
  let ⟨same⟩ ← ensure (bytes = old.bytes) "different original version pool"
  return (by cases old; subst bytes; exact keep)

abbrev LinkedNameSource (dst : ByteArray) :=
  (old : ByteArray) → (span : Span) →
  Except String ((pool : ByteArray) × (span.bytes dst = pool) ×' KeptNames ⟨old⟩ ⟨pool⟩)

def PoolOrigin.linked (p : PoolOrigin dst new) (keep : KeptNames old new) : LinkedNameSource dst :=
  fun bytes span => do
    let ⟨same⟩ ← ensure (span.pos = p.span.pos ∧ span.len=p.span.len) "independent linked pool span"
    let license ← oldPool keep bytes
    have eqSpan (a b : Span) (h : a.pos=b.pos ∧ a.len=b.len) : a=b := by cases a; cases b; simp_all
    have area := eqSpan span p.span same
    return ⟨new.bytes,area ▸ p.bytes,license⟩

def PoolOrigin.forRole (p : PoolOrigin dst new) (keep : KeptNames old new) (v : View) (a b : PathNameRole)
    (read : ∃ x, v.mappedPool dst b.layers b.rows = .ok (x,b.pool)) : Except String (KeptNames ⟨a.pool⟩ ⟨b.pool⟩) := do
  let ⟨e⟩ ← p.mapped v b read
  let before ← oldPool keep a.pool
  return (by rw [e]; exact before)
end FixedOrigin.Version
#print axioms FixedOrigin.Version.PoolOrigin.forRole
