import CacheImportLocal
open Patchelf.Elf Patchelf.Elf.ClassView StoredNeeded PathVersionNeeds VersionSupport
namespace CacheRoles

abbrev CommonBytes (src : ByteArray) (ws : Words) (v w : View) (a b : PathNameRole) :=
  ∀ va n : Nat, Except String {raw : ByteArray //
    v.runtimeBytes (some a.layers) src va n = .ok raw ∧
    w.runtimeBytes (some b.layers) (emit src ws) va n = .ok raw}

/-- Materialize only the bounded original header chain. -/
private def headers (src : ByteArray) (v : View) (a : PathNameRole) (start : Nat) :
    Except String (List Nat) := do
  let mut domain := []
  let mut va := start
  for _ in [:src.size/20+1] do
    let raw ← v.runtimeBytes (some a.layers) src va 20
    domain := va::domain
    let step := v.format.read raw 16 4
    if step == 0 then return domain
    va := va+step
  throw "unterminated version definitions"

def localCertificate (src : ByteArray) (ws : Words) (v w : View) (a b : PathNameRole)
    (fmt : w.format = v.format) (tags : defRoots b = defRoots a) (bytes : CommonBytes src ws v w a b) :
    Except String (PLift (localIndices (emit src ws) w b = localIndices src v a)) := do
  if none : defRoots a = #[] then return ⟨localReplay src ws v w a b fmt tags (.inl none)⟩
  let some (tag,start) := (defRoots a)[0]? | throw "missing definition root"
  if single : defRoots a = #[(tag,start)] then
    let domain ← headers src v a start
    if first : start ∈ domain then
      let ⟨walk⟩ ← allFacts (P := fun va =>
        w.runtimeBytes (some b.layers) (emit src ws) va 20 = v.runtimeBytes (some a.layers) src va 20 ∧
        ∃ raw, v.runtimeBytes (some a.layers) src va 20 = .ok raw ∧
          (v.format.read raw 16 4 ≠ 0 → va+v.format.read raw 16 4 ∈ domain)) (fun va => do
        let ⟨raw,old,new⟩ ← bytes va 20
        if closed : v.format.read raw 16 4 ≠ 0 → va+v.format.read raw 16 4 ∈ domain then
          return ⟨new.trans old.symm,raw,old,closed⟩
        else throw "missing successor header") domain
      return ⟨localReplay src ws v w a b fmt tags (.inr ⟨tag,start,single,domain,first,walk⟩)⟩
    else throw "missing initial header"
  else throw "duplicate definition root"

def keepImports (src : ByteArray) (ws : Words) (v w : View) (a b : PathNameRole)
    (fmt : w.format = v.format) (names : b.symbols = a.symbols) (uses : b.uses = a.uses)
    (coords : roots b = roots a) (tags : defRoots b = defRoots a) (bytes : CommonBytes src ws v w a b) :
    Except String (PLift (∀ d, roleImports (emit src ws) w b d = roleImports src v a d)) := do
  if empty : a.uses = #[] then
    return ⟨fun d => (no_uses _ _ _ d (uses.trans empty)).trans (no_uses _ _ _ d empty).symm⟩
  let select := fun k => dynamicValue (roots a) k "ambiguous import coordinate" "missing import coordinate"
  let ⟨sym,hs⟩ ← marked (select 6)
  let ⟨ver,hv⟩ ← marked (select 0x6ffffff0)
  let eqRead := fun va n => w.runtimeBytes (some b.layers) (emit src ws) va n = v.runtimeBytes (some a.layers) src va n
  let ⟨safe⟩ ← allFacts (P := fun i => eqRead (sym+i*v.format.symbol.size) v.format.symbol.size ∧ eqRead (ver+i*2) 2)
    (fun i => do
      let ⟨_,oldSym,newSym⟩ ← bytes (sym+i*v.format.symbol.size) v.format.symbol.size
      let ⟨_,oldVer,newVer⟩ ← bytes (ver+i*2) 2
      return ⟨newSym.trans oldSym.symm,newVer.trans oldVer.symm⟩)
    ((a.uses.toList.map (·.2.2)).eraseDups)
  have hit (u : Use) (hu : u ∈ a.uses) : u.2.2 ∈ (a.uses.toList.map (·.2.2)).eraseDups := by
    simpa using (List.mem_map.mpr ⟨u,by simpa using hu,rfl⟩ : u.2.2 ∈ a.uses.toList.map (·.2.2))
  let ⟨localEq⟩ ← localCertificate src ws v w a b fmt tags bytes
  return ⟨fun d => role_frame _ _ _ _ _ _ d fmt names uses coords sym ver hs hv
    (fun u hu => (safe _ (hit u hu)).1) (fun u hu => (safe _ (hit u hu)).2) localEq⟩
end CacheRoles
#print axioms CacheRoles.keepImports
