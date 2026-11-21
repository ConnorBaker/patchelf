import AssignedSlice
import ModeVirtualFrame
open Patchelf Elf ClassView StoredNeeded VersionReference
namespace ModeVersions

/-- The mapped origin remains fixed; its assigned bytes may differ. -/
def mappedAssignment (v : View) (src : ByteArray) (ws : Words) (ls : List LoadPages) (a n : Nat) :
    Except String {b // v.runtimeBytes (some ls) (emit src ws) a n=.ok b} := do
  match hr : v.runtimeOrigin (some ls) src a n with
  | .ok area =>
    if fits : area.pos+area.len ≤ src.size then
      return ⟨assignedWindow src ws area fits, by
        have origin : v.runtimeOrigin (some ls) (emit src ws) a n = .ok area := by
          apply Eq.trans _ hr
          simp only [View.runtimeOrigin, emit_size]
          split <;> rfl
        simp only [View.runtimeBytes, origin]
        exact congrArg Except.ok (window_eq src ws area fits)⟩
    throw "version word outside original file"
  | .error _ =>
    let ⟨b,_,fresh⟩ ← ModeObjects.protectedRead v src ws ls a n
    return ⟨b,fresh⟩

deriving instance DecidableEq for Request
deriving instance DecidableEq for Binding

def checkBindings (f : Format) (req : List Requirement) (pairs : List Names) (allow : Bool)
    (t u : MappedVersym.Table) :
    Except String (PLift (bindings f req pairs allow t = bindings f req pairs allow u)) := do
  if len : t.indices.size/2 = u.indices.size/2 then
    let get := fun (x : MappedVersym.Table) i =>
      binding f req pairs x.symbols i (f.read x.indices (i*2) 2) allow
    if stable : ∀ i : Fin (t.indices.size/2), get t i.val=get u i.val then
      return ⟨by
        unfold bindings
        rw [←len]
        exact List.map_congr_left fun i hi => stable ⟨i,List.mem_range.mp hi⟩⟩
    throw "selected version request changed"
  throw "different VERSYM halfword count"

end ModeVersions
