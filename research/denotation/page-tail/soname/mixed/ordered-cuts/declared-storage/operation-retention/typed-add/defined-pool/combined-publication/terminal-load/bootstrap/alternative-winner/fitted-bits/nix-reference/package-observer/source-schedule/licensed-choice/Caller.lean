import Within
open Patchelf Elf ClassView StoredNeeded CLI SourceWindow
namespace Within

def setup (src text : ByteArray) (va : Nat) : Except String (View × Nat × Words) := do
  need (va ≥ 31) "source window extends below zero"
  let (v,ls) ← mapped src
  let area ← v.runtimeOrigin (some ls) src (va-31) 63
  let some roles ← pathNameSource src | throw "no elected path"
  let p ← MappedPathSet.prepare src roles 29 true text.isEmpty
  let some (_,ws) ← planPathIndices p.format src text p.sites (fun _ => true) p.fixed p.reads
    | throw "no stored path assignment"
  return (v,area.pos,ws)

def proposal (src text key : ByteArray) (va : Nat) (mask : UInt8) : Except String (Option ByteArray) := do
  let (v,base,ws) ← setup src text va
  if h : base+31 < src.size then return image src key ⟨base+31,h⟩ mask ws (reads src v base)
  else throw "source operand outside file"

theorem fromSource (r : Backed src va base) (above : va ≥ 31)
    (rolesRead : pathNameSource src = .ok (some roles))
    (plan : MappedPathSet.prepare src roles 29 true text.isEmpty = .ok p)
    (resources : PathIndex.Resources p.format src text p.sites (fun _ => true) picked p.fixed p.reads)
    (key : ByteArray) (mask : UInt8) :
    proposal src text key va mask = .ok (image src key ⟨base+31,by have := r.bounds; omega⟩ mask
      (PathIndex.words p.format picked ++ p.fixed) (reads src r.v base)) := by
  have fit : base+31 < src.size := by have := r.bounds; omega
  simp [proposal,setup,mapped,need,above,r.parsed,r.activation,r.origin,rolesRead,plan,
    planPathIndices_useful resources,fit,Bind.bind,Except.bind,Pure.pure,Except.pure]

end Within
