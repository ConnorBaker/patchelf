import ImportFrame
import VersionForecast
open Patchelf Elf ClassView StoredNeeded MappedPathSet I386Image PoolIndex PoolSource PathVersionNeeds
namespace FinalVersion

def allOn {P : α → Prop} (xs : List α) (qualify : (a : α) → E (PLift (P a))) :
    E (PLift (∀ a ∈ xs, P a)) := do
  match xs with
  | [] => return ⟨by simp⟩
  | a::tl =>
    let ⟨first⟩ ← qualify a
    let ⟨rest⟩ ← allOn tl qualify
    return ⟨by simpa using And.intro first rest⟩

def common (file : SourceReads.File) (v w : View) (a b : PathNameRole) (addr n : Nat)
    (fid : file=SourceReads.actual out) (src : ByteArray) : E (PLift
    (w.runtimeBytes (some b.layers) out addr n = v.runtimeBytes (some a.layers) src addr n)) := do
  let ⟨orig,got⟩ ← getRead (v.runtimeBytes (some a.layers) src addr n)
  let ⟨fresh,next⟩ ← getRead (SourceReads.bytes file w b.layers addr n)
  let ⟨agreed⟩ ← demand (fresh=orig) "source-assigned selected import cell differs"
  return ⟨by rw [fid,SourceReads.bytes_actual] at next; rw [next,got,agreed]⟩

def perRole (file : SourceReads.File) (src : ByteArray) (v w : View) (a b : PathNameRole)
    (fid : file=SourceReads.actual out) : E (PLift (∀ d, roleImports out w b d=roleImports src v a d)) := do
  let ⟨uses⟩ ← demand (b.uses=a.uses) "relocation uses differ"
  if empty : a.uses=#[] then
    return ⟨fun d => (no_uses _ _ _ d (uses.trans empty)).trans (no_uses _ _ _ d empty).symm⟩
  let ⟨frame⟩ ← demand (w.format=v.format ∧ b.symbols=a.symbols ∧ roots b=roots a)
    "version symbol election differs"
  let ⟨absent⟩ ← demand (b.rows.filter (·.1==0x6ffffffc)=#[] ∧ a.rows.filter (·.1==0x6ffffffc)=#[])
    "local version-definition root outside moved profile"
  let coord := fun k => dynamicValue (roots a) k "ambiguous import coordinate" "missing import coordinate"
  let ⟨sy,syRoot⟩ ← getRead (coord 6)
  let ⟨ve,veRoot⟩ ← getRead (coord 0x6ffffff0)
  let ids := (a.uses.toList.map (·.2.2)).eraseDups
  let eqRead := fun va n => w.runtimeBytes (some b.layers) out va n = v.runtimeBytes (some a.layers) src va n
  let ⟨each⟩ ← allOn (P := fun i => eqRead (sy+i*v.format.symbol.size) v.format.symbol.size ∧ eqRead (ve+i*2) 2) ids (fun i => do
    let ⟨syms⟩ ← common file v w a b (sy+i*v.format.symbol.size) v.format.symbol.size fid src
    let ⟨vers⟩ ← common file v w a b (ve+i*2) 2 fid src
    return ⟨syms,vers⟩)
  have incl (u : Use) (h : u ∈ a.uses) : u.2.2 ∈ ids := by
    simpa [ids] using (List.mem_map.mpr ⟨u,by simpa using h,rfl⟩ : u.2.2 ∈ a.uses.toList.map (·.2.2))
  return ⟨fun d => role_frame _ _ _ _ _ _ d frame.1 frame.2.1 uses frame.2.2 sy ve syRoot veRoot
    (fun u h => (each _ (incl u h)).1) (fun u h => (each _ (incl u h)).2)
    ((local_absent _ _ _ absent.1).trans (local_absent _ _ _ absent.2).symm)⟩

end FinalVersion
