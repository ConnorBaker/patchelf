import DefinitionFrame
namespace VersionSupport
open Patchelf.Elf Patchelf.Elf.ClassView StoredNeeded PathVersionNeeds
abbrev DefinitionRootsFrame (src ws v) (r : PathNameRole) :=
  defRoots r = #[] ∨ ∃ tag start, defRoots r = #[(tag,start)] ∧ DefinitionFrame src ws v r start

/-- Enumerate only virtual headers reached in the original role. -/
private def headerAddresses (src : ByteArray) (v : View) (r : PathNameRole) (start : Nat) :
    Except String (List Nat) := do
  let mut domain := []
  let mut va := start
  for _ in [:src.size/20+1] do
    let raw ← v.runtimeBytes (some r.layers) src va 20
    domain := va::domain
    let next := v.format.read raw 16 4
    if next == 0 then return domain
    va := va+next
  throw "unterminated definition header support"

def qualifyDefinitions (src : ByteArray) (ws : Words) (v : View) (r : PathNameRole) :
    Except String (PLift (DefinitionRootsFrame src ws v r)) := do
  if empty : defRoots r = #[] then return ⟨.inl empty⟩
  let some (tag,start) := (defRoots r)[0]? | throw "missing definition root"
  if single : defRoots r = #[(tag,start)] then
    let domain ← headerAddresses src v r start
    if seen : start ∈ domain then
      let license ← licensedCell src ws
      let ⟨closed⟩ ← allFacts (P := fun va => VirtualFrame src ws v r.layers va 20 ∧
        ∃ raw, v.runtimeBytes (some r.layers) src va 20 = .ok raw ∧
        (v.format.read raw 16 4 ≠ 0 → va+v.format.read raw 16 4 ∈ domain)) (fun va => do
        let ⟨keep⟩ ← virtualFrame src ws v r.layers va 20 license
        let ⟨raw,read⟩ ← marked (v.runtimeBytes (some r.layers) src va 20)
        if next : v.format.read raw 16 4 ≠ 0 → va+v.format.read raw 16 4 ∈ domain then
          return ⟨keep,raw,read,next⟩
        else throw "missing successor definition header") domain
      return ⟨.inr ⟨tag,start,single,⟨domain,seen,closed⟩⟩⟩
    else throw "missing original definition header"
  else throw "duplicate definition root"

def MixedSource (src : ByteArray) (ws : Words) (v : View) (r : PathNameRole) : Prop :=
  r.uses = #[] ∨ OrdinalFrame src ws v r ∧ DefinitionRootsFrame src ws v r

def qualifyMixed (src : ByteArray) (ws : Words) (v : View) (r : PathNameRole) :
    Except String (PLift (MixedSource src ws v r)) := do
  if empty : r.uses = #[] then return ⟨.inl empty⟩
  else
    let ⟨ordinals⟩ ← qualifyImports src ws v r
    let ⟨defs⟩ ← qualifyDefinitions src ws v r
    return ⟨.inr ⟨ordinals.resolve_left empty,defs⟩⟩

theorem mixed_imports_reopened (h : a.uses = #[] ∨ OrdinalFrame src ws v a)
    (defs : DefinitionRootsFrame src ws v a) (layers : b.layers = a.layers)
    (names : b.symbols = a.symbols) (uses : b.uses = a.uses)
    (coords : roots b = roots a) (tags : defRoots b = defRoots a) :
    roleImports (emit src ws) v b d = roleImports src v a d :=
  imports_of_definitions h layers names uses coords (definitions_reopened _ _ defs layers tags)
theorem source_imports (qualified : (qualifyMixed src ws v a).isOk = true)
    (layers : b.layers = a.layers) (names : b.symbols = a.symbols) (uses : b.uses = a.uses)
    (coords : roots b = roots a) (tags : defRoots b = defRoots a) :
    roleImports (emit src ws) v b d = roleImports src v a d := by
  have admitted : MixedSource src ws v a := by
    cases result : qualifyMixed src ws v a with
    | error => simp [result,Except.isOk,Except.toBool] at qualified
    | ok cert => exact cert.down
  rcases admitted with empty | ⟨cells,defs⟩
  · rw [no_uses _ _ _ _ (uses.trans empty),no_uses _ _ _ _ empty]
  · exact mixed_imports_reopened (.inr cells) defs layers names uses coords tags
end VersionSupport
#print axioms VersionSupport.mixed_imports_reopened
#print axioms VersionSupport.source_imports
