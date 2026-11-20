import Patchelf.Elf.MappedPathSet
import SonameProjection
open Patchelf.Elf ClassView MappedPathSet StoredNeeded
open Patchelf.Research Soname
namespace CountedStored
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
abbrev visible (r : ByteArray) := r.extract 0 (r.data.findIdx (· == 0))

def originalWords (src raw : ByteArray) (force : Bool) :
    Except String {r : PathNameSource × Words // pathNameSource src = .ok (some r.1) ∧
      src ≠ emit src r.2 ∧
      (retainRuntimeRelocations src (emit src r.2) = .ok () → MappedPathSet.stored src r.1 (if force then 15 else 29) (visible raw) true (some raw) = .ok (emit src r.2))} := do
  let ⟨opt,h⟩ ← marked (pathNameSource src)
  let ⟨s,e⟩ ← StoredNeeded.stored opt
  let tag := if force then 15 else 29
  let ⟨p,plan⟩ ← marked (prepare src s tag true false (counted := some raw))
  let ⟨first,firstRead⟩ ← StoredNeeded.stored p.sites[0]?
  let ⟨opt,planned⟩ ← marked (planPathIndices p.format src (visible raw) p.sites (fun _ => true) p.fixed p.reads)
  let ⟨⟨chosen,ws⟩,present⟩ ← StoredNeeded.stored opt
  let ⟨safe⟩ ← demand (Licensed src ws []) "unlicensed proposed bytes"
  let ⟨⟨a,b⟩,dist⟩ ← StoredNeeded.stored (ws.find? fun (a,b) => a.bytes src != b)
  have different : a.bytes src ≠ b := by simpa only [bne_iff_ne] using List.find?_some dist
  have after := emit_word safe (List.mem_of_find?_eq_some dist)
  have run := planned.trans (congrArg Except.ok present)
  return ⟨(s,ws),h.trans (congrArg Except.ok e),fun eq => different (eq ▸ after),by
    intro retained
    simp [MappedPathSet.stored,tag,plan,firstRead,assignPathIndices,run,retained,
      Bind.bind,Except.bind,Pure.pure,Except.pure]⟩
end CountedStored
#print axioms CountedStored.originalWords
