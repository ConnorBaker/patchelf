import ObjectValues
open Patchelf.Elf ClassView StoredNeeded
open FixedOrigin.Version
namespace FixedOrigin.Objects

def runtimeEmpty (src : ByteArray) (q : Output dst) (s t : PathNameSource) (a b : PathNameRole) :
    Except String (PLift (MappedPathSet.runtimeObjectValues src s a =
      MappedPathSet.runtimeObjectValues dst t b)) := do
  let ⟨format⟩ ← ensure (t.view.format.wide = s.view.format.wide ∧ t.view.format.msb = s.view.format.msb)
    "different object ELF format"
  have fmt : t.view.format = s.view.format := by cases h : t.view.format; cases j : s.view.format; simp_all
  let ca := a.symbols.foldl (fun n names => max n names.size) 0
  let cb := b.symbols.foldl (fun n names => max n names.size) 0
  let ⟨counts⟩ ← ensure (cb = ca) "different runtime object cardinality bound"
  let ⟨objects,old⟩ ← marked (MappedPathSet.runtimeObjects src s a)
  let ⟨empty⟩ ← ensure (objects = []) "defined runtime objects require individual enrollment"
  have finish (kept : MappedPathSet.runtimeObjects dst t b = MappedPathSet.runtimeObjects src s a) :
      MappedPathSet.runtimeObjectValues src s a = MappedPathSet.runtimeObjectValues dst t b := by
    simp only [MappedPathSet.runtimeObjectValues,kept,old,empty,bind,Except.bind,objectValues,List.mapM_nil,pure,Except.pure]
  if zero : ca = 0 then
    return ⟨finish (by simp [MappedPathSet.runtimeObjects,show a.symbols.foldl (fun n names => max n names.size) 0 = ca from rfl,
      show b.symbols.foldl (fun n names => max n names.size) 0 = cb from rfl,counts,zero])⟩
  else
    let ⟨va,root⟩ ← marked (dynamicValue a.rows 6 "ambiguous object symbols" "missing object symbols")
    let ⟨vb,root'⟩ ← marked (dynamicValue b.rows 6 "ambiguous object symbols" "missing object symbols")
    let ⟨raw,read⟩ ← marked (s.view.runtimeBytes (some a.layers) src va (ca*s.view.format.symbol.size))
    let ⟨fresh,seen⟩ ← Output.mapped q t.view b.layers ⟨vb,cb*t.view.format.symbol.size⟩
    let ⟨same⟩ ← ensure (fresh = raw) "changed runtime object symbol rows"
    have kept : MappedPathSet.runtimeObjects dst t b = MappedPathSet.runtimeObjects src s a := by
      simp only [MappedPathSet.runtimeObjects,show a.symbols.foldl (fun n names => max n names.size) 0 = ca from rfl,
        show b.symbols.foldl (fun n names => max n names.size) 0 = cb from rfl,counts,beq_iff_eq,zero,↓reduceIte,root,root',bind,Except.bind]
      have newRead : t.view.runtimeBytes (some b.layers) dst vb (ca*s.view.format.symbol.size) = .ok raw := by
        simpa only [counts,fmt,same] using seen
      rw [fmt,read,newRead]
    return ⟨finish kept⟩
end FixedOrigin.Objects
#print axioms FixedOrigin.Objects.runtimeEmpty
