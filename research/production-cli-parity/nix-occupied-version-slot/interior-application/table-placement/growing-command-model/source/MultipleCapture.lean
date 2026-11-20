import MultipleSource
open Patchelf.Elf Patchelf.CLI GrowRows
namespace FixedOrigin.Multiple

private def opt (v : Option α) (msg : String) : Except String {x // v=some x} :=
  match v with
  | some x => return ⟨x,rfl⟩
  | none => throw msg

private def gate (p : Prop) [Decidable p] (msg : String) : Except String (PLift p) :=
  if h : p then return ⟨h⟩ else throw msg

def capture (h : Source src e path) : Except String (Route h) := do
  let ⟨rows,rd⟩ ← opt e.dynamic "missing DYNAMIC"
  let ⟨pool,pd⟩ ← opt e.dynstr "missing DT_STRTAB"
  let ⟨i,ri⟩ ← opt (finalTagIndex rows .runpath) "missing RUNPATH"
  let ⟨rp⟩ ← gate (finalTagIndex rows .rpath = none) "additional RPATH"
  let ⟨cell⟩ ← gate (rows[i]? = some h.row) "other RUNPATH elected"
  let ⟨st⟩ ← gate (e.dynstrIdx.bind (e.sections[·]?)).isSome "missing pool section"
  let ⟨⟨lo,hi⟩,b⟩ ← opt ((selected src e h.v h.row path).map Prod.fst) "missing exclusive interval"
  let ⟨grow⟩ ← gate (hi-lo < path.size) "request fits the elected interval"
  let ⟨common⟩ ← gate (update e pool rows i lo hi path = h.edited false) "typed SET records differ"
  let ⟨nocover⟩ ← gate (coverDynamicGrowth? src e ((PoolGrowth.extend? e (h.edited false)).getD (h.edited false))).isNone "distinct dynamic placement"
  return ⟨rows,pool,i,lo,hi,rd,pd,ri,rp,cell,st,b,grow,common,nocover⟩

theorem Route.shared {h : Source src e path} (a : Route h) : encodePathEditWith {} src e (h.edited false) =
    encodePathEditWith {} src e (h.edited false) (some src) := by
  unfold encodePathEditWith
  simp only [ordinary_same h a]
end FixedOrigin.Multiple
#print axioms FixedOrigin.Multiple.capture
