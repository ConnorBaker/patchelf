import BackedPairs
open Patchelf.Elf ClassView Encoder StoredNeeded
open FixedOrigin.Version
namespace FixedOrigin.Objects.Independent

structure MappedCopy (src dst : ByteArray) (v u : View) (left right : List LoadPages) (a b : Span) where
  bytes : ByteArray
  original : v.runtimeBytes (some left) src a.pos a.len = .ok bytes
  emitted : u.runtimeBytes (some right) dst b.pos b.len = .ok bytes

def mappedCopy (src : ByteArray) (image : Image dst model) (v u : View)
    (left right : List LoadPages) (a b : Span) : Except String (MappedCopy src dst v u left right a b) := do
  let ⟨old,ao⟩ ← match h : pageOrigin left a with
    | none => throw "split original symbol backing"
    | some p => pure (⟨p,h⟩ : {p // pageOrigin left a = some p})
  let ⟨fresh,bo⟩ ← match h : pageOrigin right b with
    | none => throw "split planned symbol backing"
    | some p => pure (⟨p,h⟩ : {p // pageOrigin right b = some p})
  let resource ← sectionResource src model v ⟨old,a.len⟩ ⟨fresh,b.len⟩
  let ⟨fit⟩ ← ensure (old+a.len ≤ src.size) "unbacked source symbols"
  have target := image.window resource.window
  have bf : fresh+b.len ≤ dst.size := by
    have eq := resource.newSlice
    have hi := resource.right
    have lo := congrArg Span.pos eq
    have width := congrArg Span.len eq
    dsimp at lo width
    omega
  have ar := runtime_at_file v src left a ⟨old,a.len⟩ ao rfl fit
  have br := runtime_at_file u dst right b ⟨fresh,b.len⟩ bo rfl bf
  return ⟨(⟨old,a.len⟩ : Span).bytes src,ar,br.trans (congrArg Except.ok (resource.read target.2).symm)⟩

def runtimeEmpty (src : ByteArray) (image : Image dst model) (s t : PathNameSource) (a b : PathNameRole) :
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
    let ⟨raw,read,seen⟩ ← mappedCopy src image s.view t.view a.layers b.layers
      ⟨va,ca*s.view.format.symbol.size⟩ ⟨vb,cb*t.view.format.symbol.size⟩
    have kept : MappedPathSet.runtimeObjects dst t b = MappedPathSet.runtimeObjects src s a := by
      simp only [MappedPathSet.runtimeObjects,show a.symbols.foldl (fun n names => max n names.size) 0 = ca from rfl,
        show b.symbols.foldl (fun n names => max n names.size) 0 = cb from rfl,counts,beq_iff_eq,zero,↓reduceIte,root,root',bind,Except.bind]
      have newRead : t.view.runtimeBytes (some b.layers) dst vb (ca*s.view.format.symbol.size) = .ok raw := by
        simpa only [counts,fmt] using seen
      rw [fmt,read,newRead]
    return ⟨finish kept⟩

end FixedOrigin.Objects.Independent
#print axioms FixedOrigin.Objects.Independent.runtimeEmpty
