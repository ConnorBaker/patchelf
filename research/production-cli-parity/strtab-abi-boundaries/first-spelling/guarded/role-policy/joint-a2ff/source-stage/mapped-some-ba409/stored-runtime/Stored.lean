import Patchelf.Elf.MappedPathSet
import StoredProjection
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.ClassView.MappedPathSet Patchelf.Research.Soname
namespace RealStored
set_option maxHeartbeats 1000000
attribute [local irreducible] prepare paths pathNameSource retainRuntimeRelocations qualifyStored chosen chooseSet
open StoredNeeded
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

def qualifies (src text : ByteArray) (force : Bool) :
    Except String (PLift (∃ source out,
      pathNameSource src = .ok (some source) ∧
      stored src source (if force then 15 else 29) text = .ok out ∧
      src ≠ out ∧ retainRuntimeRelocations src out = .ok ())) := do
  let tag := if force then 15 else 29
  match input : pathNameSource src, orig : view src with
  | .ok (some s), .ok v =>
    let ⟨p,plan⟩ ← marked (prepare src s tag true (text.isEmpty && !false))
    match firstRead : p.sites[0]?, candidates : planPathIndices p.format src text p.sites (fun _ => true) p.fixed p.reads with
    | some first,.ok (some (picked,ws)) =>
      let ⟨rel⟩ ← qualifyStored v src ws orig
      let ⟨license⟩ ← demand (Licensed src ws p.reads) "old coordinates or overlapping assignments"
      match hit : ws.find? (fun (span,b) => span.bytes src != b) with
      | none => throw "no original distinguishing word"
      | some (span,b) => return ⟨by
          have word := emit_word license (List.mem_of_find?_eq_some hit)
          have diff : span.bytes src ≠ b := by simpa only [bne_iff_ne] using List.find?_some hit
          have changed : src ≠ emit src ws := fun eq => diff (eq ▸ word)
          have prepared : prepare src s (if force then 15 else 29) true text.isEmpty = .ok p := by simpa [tag] using plan
          exact ⟨s,emit src ws,rfl,by
            simp [MappedPathSet.stored,prepared,firstRead,assignPathIndices,candidates,rel,Bind.bind,Except.bind,Pure.pure,Except.pure],
            changed,rel⟩⟩
    | _,_ => throw "no licensed stored placement"
  | _,_ => throw "no acquired source"
end RealStored

#print axioms RealStored.qualifies
