import ImportFrame
import Dirty
namespace VersionSupport
open Patchelf.Elf Patchelf.Elf.ClassView StoredNeeded PathVersionNeeds

structure OrdinalFrame (src : ByteArray) (ws : Words) (v : View) (r : PathNameRole) : Prop where
  addresses : ∃ sym ver,
    dynamicValue (roots r) 6 "ambiguous import coordinate" "missing import coordinate" = .ok sym ∧
    dynamicValue (roots r) 0x6ffffff0 "ambiguous import coordinate" "missing import coordinate" = .ok ver ∧
    ∀ u ∈ r.uses, VirtualFrame src ws v r.layers (sym+u.2.2*v.format.symbol.size) v.format.symbol.size ∧
      VirtualFrame src ws v r.layers (ver+u.2.2*2) 2

def qualifyImports (src : ByteArray) (ws : Words) (v : View) (r : PathNameRole) :
    Except String (PLift (r.uses = #[] ∨ OrdinalFrame src ws v r)) := do
  if empty : r.uses = #[] then return ⟨.inl empty⟩
  let select := fun k => dynamicValue (roots r) k "ambiguous import coordinate" "missing import coordinate"
  let ⟨sym,hs⟩ ← marked (select 6)
  let ⟨ver,hv⟩ ← marked (select 0x6ffffff0)
  let one ← licensedCell src ws
  let ⟨kept⟩ ← allFacts (P := fun u : Use =>
    VirtualFrame src ws v r.layers (sym+u.2.2*v.format.symbol.size) v.format.symbol.size ∧
      VirtualFrame src ws v r.layers (ver+u.2.2*2) 2) (fun u => do
    let x ← virtualFrame src ws v r.layers (sym+u.2.2*v.format.symbol.size) v.format.symbol.size one
    let y ← virtualFrame src ws v r.layers (ver+u.2.2*2) 2 one
    return ⟨x.down,y.down⟩) r.uses.toList
  return ⟨.inr ⟨sym,ver,hs,hv,fun u hu => kept u (by simpa using hu)⟩⟩

theorem imports_of_definitions (h : a.uses = #[] ∨ OrdinalFrame src ws v a)
    (layers : b.layers = a.layers) (names : b.symbols = a.symbols)
    (uses : b.uses = a.uses) (coords : roots b = roots a)
    (read : localIndices (emit src ws) v b = localIndices src v a) :
    roleImports (emit src ws) v b d = roleImports src v a d := by
  rcases h with empty | ⟨sym,ver,hs,hv,kept⟩
  · rw [no_uses _ _ _ _ (uses.trans empty),no_uses _ _ _ _ empty]
  · apply role_frame _ _ _ _ _ _ _ rfl names uses coords sym ver hs hv
    · intro u hu; rw [layers]; exact virtual_eq (kept u hu).1
    · intro u hu; rw [layers]; exact virtual_eq (kept u hu).2
    · exact read

theorem imports_reopened (h : a.uses = #[] ∨ OrdinalFrame src ws v a)
    (layers : b.layers = a.layers) (names : b.symbols = a.symbols)
    (uses : b.uses = a.uses) (coords : roots b = roots a)
    (srcDef : a.rows.filter (·.1 == 0x6ffffffc) = #[])
    (outDef : b.rows.filter (·.1 == 0x6ffffffc) = #[]) :
    roleImports (emit src ws) v b d = roleImports src v a d := by
  apply imports_of_definitions h layers names uses coords
  rw [local_absent _ _ _ outDef,local_absent _ _ _ srcDef]
end VersionSupport
