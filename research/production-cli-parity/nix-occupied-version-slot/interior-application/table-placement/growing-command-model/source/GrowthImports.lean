import GrowthVersionWindow
import ImportFrame
open Patchelf.Elf Patchelf.Elf.ClassView StoredNeeded PathVersionNeeds VersionSupport
namespace FixedOrigin.Version

def keepImports (src : ByteArray) (q : Output dst) (v w : View) (a b : PathNameRole)
    (fmt : w.format = v.format) (names : b.symbols = a.symbols) (uses : b.uses = a.uses)
    (coords : roots b = roots a) (aDefs : a.rows.filter (·.1 == 0x6ffffffc) = #[]) (bDefs : b.rows.filter (·.1 == 0x6ffffffc) = #[]) :
    Except String (PLift (∀ d, roleImports dst w b d = roleImports src v a d)) := do
  if empty : a.uses = #[] then
    return ⟨fun d => (no_uses _ _ _ d (uses.trans empty)).trans (no_uses _ _ _ d empty).symm⟩
  let select := fun k => dynamicValue (roots a) k "ambiguous import coordinate" "missing import coordinate"
  let ⟨sym,hs⟩ ← marked (select 6)
  let ⟨ver,hv⟩ ← marked (select 0x6ffffff0)
  let eqRead := fun va n => w.runtimeBytes (some b.layers) dst va n = v.runtimeBytes (some a.layers) src va n
  let ⟨safe⟩ ← allFacts (P := fun i => eqRead (sym+i*v.format.symbol.size) v.format.symbol.size ∧ eqRead (ver+i*2) 2)
    (fun i => do
      let ⟨_,oldSym,newSym⟩ ← q.common src v w a b (sym+i*v.format.symbol.size) v.format.symbol.size
      let ⟨_,oldVer,newVer⟩ ← q.common src v w a b (ver+i*2) 2
      return ⟨newSym.trans oldSym.symm,newVer.trans oldVer.symm⟩)
    ((a.uses.toList.map (·.2.2)).eraseDups)
  have hit (u : Use) (hu : u ∈ a.uses) : u.2.2 ∈ (a.uses.toList.map (·.2.2)).eraseDups := by
    simpa using (List.mem_map.mpr ⟨u,by simpa using hu,rfl⟩ : u.2.2 ∈ a.uses.toList.map (·.2.2))
  have localEq := (local_absent dst w b bDefs).trans (local_absent src v a aDefs).symm
  return ⟨fun d => role_frame _ _ _ _ _ _ d fmt names uses coords sym ver hs hv
    (fun u hu => (safe _ (hit u hu)).1) (fun u hu => (safe _ (hit u hu)).2) localEq⟩
end FixedOrigin.Version
#print axioms FixedOrigin.Version.keepImports
