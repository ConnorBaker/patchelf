import FrontResources
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
namespace Patchelf.Research.WithdrawInput
local instance : DecidableEq Span := fun ⟨p,n⟩ ⟨q,m⟩ => by simp only [Span.mk.injEq]; infer_instance
deriving instance DecidableEq for RuntimeCacheNote
def fact (P : Prop) [Decidable P] (why : String) : Except String (PLift P) :=
  if p : P then .ok ⟨p⟩ else .error why
structure Owner (src : ByteArray) where
  v : View
  pe : ParsedElf
  n : RuntimeCacheNote
  idx : Nat
  desc : ByteArray
  rowkind : Nat
  vendor : ByteArray
  viewOK : view src=.ok v
  parsed : parse src=.ok pe
  cacheNote : v.runtimeCacheNotes src=.ok [n]
  notes : Array (List NoteMeaning)
  groupRead : v.noteMeanings src=.ok notes
  groupShape : notes[n.segment]?=some [(rowkind,vendor,desc)]
  dso : (pe.elf.header.objType == 3 && pe.elf.header.machine.toNat == 183) = true
  unnamed : (pe.elf.findIdxByName ResolutionCache.sectionName.toByteArray).isNone = true
  ownership : ResolutionCache.cacheOwner src pe.elf=.ok (some (idx,some n))
  cache : (rowkind == nixCacheNoteType.toNat && vendor == nixCacheOwner) = true
  layout :
    let p := fun k => v.format.field src v.format.program (v.phBase n.segment) k
    let s := fun k => v.format.field src v.format.sectionTable (v.shBase idx) k
    (p .kind == 4 && s .kind == 7 && n.area == n.record &&
      n.area.pos == p .offset && n.area.len == p .fileSize && p .fileSize == p .memorySize &&
      s .offset == n.area.pos && s .fileSize == n.area.len && s .address == p .address) = true
def Owner.words (a : Owner src) (both : Bool) : Words :=
  let v := a.v
  let field := fun (span : Span) (x : Nat) => (span,encode v.format span.len x)
  let ph := field (v.format.program.locate .kind (v.phBase a.n.segment)) 0
  let sh := field (v.format.sectionTable.locate .kind (v.shBase a.idx)) 1
  ph :: (if both then [sh] else []) ++ [(a.n.descriptor,ByteArray.mk (Array.replicate a.n.descriptor.len 0))]
theorem Owner.note (a : Owner src) : CacheWord.note src=.ok a.n := by
  simp [CacheWord.note,a.parsed,Except.mapError,a.dso,Option.isNone_iff_eq_none.mp a.unnamed,a.ownership,need,bind,Except.bind,pure,Except.pure]
theorem Owner.selected (a : Owner src) : CacheOmit.writes src both=.ok (a.words both) := by
  simp [CacheOmit.writes,a.viewOK,a.cacheNote,a.groupRead,a.groupShape,a.cache,a.note,a.parsed,
    Except.mapError,a.ownership,a.layout,need,bind,Except.bind,pure,Except.pure,Owner.words]
def sourceOwner (src : ByteArray) : Except String (Owner src) := do
  let ⟨v,hv⟩ ← marked (view src)
  let ⟨pe,hpe⟩ ← marked ((parse src).mapError (fun _ => "source parse"))
  have hpe : parse src = .ok pe := by cases h : parse src <;> simp_all [Except.mapError]
  let ⟨ns,hn⟩ ← marked (v.runtimeCacheNotes src)
  let [n] := ns | throw "cache multiplicity"
  let ⟨notes,hs⟩ ← marked (v.noteMeanings src)
  let ⟨entries,he⟩ ← marked (pure notes[n.segment]? : Except String _)
  let some [(kind,name,desc)] := entries | throw "packed source NOTE"
  let ⟨o,ho⟩ ← marked (ResolutionCache.cacheOwner src pe.elf)
  let some (idx,some n') := o | throw "no runtime owner"
  let ⟨dso⟩ ← fact ((pe.elf.header.objType == 3 && pe.elf.header.machine.toNat == 183)=true) "not AArch64 ET_DYN"
  let ⟨unnamed⟩ ← fact ((pe.elf.findIdxByName ResolutionCache.sectionName.toByteArray).isNone=true) "named cache"
  let ⟨cache⟩ ← fact ((kind == nixCacheNoteType.toNat && name == nixCacheOwner)=true) "not cache"
  if same : n'=n then
    let ho := same ▸ ho
    let p := fun k => v.format.field src v.format.program (v.phBase n.segment) k
    let s := fun k => v.format.field src v.format.sectionTable (v.shBase idx) k
    let ⟨geometry⟩ ← fact ((p .kind == 4 && s .kind == 7 && n.area == n.record &&
      n.area.pos == p .offset && n.area.len == p .fileSize && p .fileSize == p .memorySize &&
      s .offset == n.area.pos && s .fileSize == n.area.len && s .address == p .address)=true) "inconsistent extent"
    return ⟨v,pe,n,idx,desc,kind,name,hv,hpe,hn,notes,hs,Except.ok.inj he,dso,unnamed,ho,cache,geometry⟩
  throw "cache owner and mapped cache differ"
end Patchelf.Research.WithdrawInput
