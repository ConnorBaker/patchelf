import SurvivingNotes
open Patchelf.Elf ClassView StoredNeeded ResolutionCache ResolutionCache.Projection
namespace Patchelf.Elf.ResolutionCache.Phases
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
deriving instance DecidableEq for Except
deriving instance DecidableEq for Span, Format, RuntimeNoteArea, RuntimeCacheNote

private def takeOk (x : Except String α) : Option {v // x=.ok v} :=
  match x with | .ok v => some ⟨v,rfl⟩ | .error _ => none

def rankOK (g : Geometry) (entry : List NoteMeaning × Nat) : Bool :=
  match g.indices[entry.2]? with
  | none => false
  | some none => entry.1.isEmpty
  | some (some j) => (survivingRows g)[j]? == some entry.2

def originalPlacement (src : ByteArray) (ws : Words) (old v : View)
    (g : Geometry) (rt : Option RuntimeCacheNote) (before : Groups) : Option (Placement src ws old v g rt before) := do
  let ⟨as,sourceRead⟩ ← takeOk (runtimeNoteAreas old src.size (fun i => old.format.field src old.format.program (old.phBase i)))
  let pairs := routes as g
  let ⟨areas,areasRead⟩ ← takeOk (runtimeNoteAreas v src.size (fun i => field src ws v.format v.format.program (v.phBase i)))
  if geom : areas = pairs.map moveArea ∧ v.format=old.format ∧ (survivingRows g).size = g.phdrs.size ∧
      v.segments.size=(survivingRows g).size then
    if ranks : ∀ entry ∈ before.toList.zipIdx, (rt.any (·.segment == entry.2)) = false →
        rankOK g entry = true then
      if prop : (∀ i ∈ (survivingRows g).toList, (before[i]!.any fun (k,n,_) => k==nixCacheNoteType.toNat && n==nixCacheOwner)=false) ∧
          (∀ j : Fin (survivingRows g).size, before[(survivingRows g)[j]]! ≠ [] → ∃ pair ∈ pairs, pair.2=j.val) ∧
          (∀ pair ∈ pairs, (survivingRows g)[pair.2]?=some pair.1.segment ∧
            pair.1.meanings old.format src = .ok before[pair.1.segment]! ∧
            cacheNotesIn old.format pair.1 (pair.1.area.bytes src) = .ok [] ∧ Licensed src ws [pair.1.area]) then
        return ⟨as,sourceRead,areasRead.trans (congrArg Except.ok geom.1),geom.2.1,geom.2.2.1,geom.2.2.2,
          (by
            intro entry member miss
            have h := ranks entry member miss
            cases eq : g.indices[entry.2]? with
            | none => simp [rankOK,eq] at h
            | some o => exact ⟨o,rfl,by cases o <;> simpa [rankOK,eq] using h⟩), (fun i hi => prop.1 i (by simpa using hi)),
            (fun j hj => prop.2.1 ⟨j,hj⟩),prop.2.2⟩
  none

def sourceReady (src : ByteArray) (e : ElfFile) : Option (Ready src e) := do
  let ⟨(some (n,rt)),hOwner⟩ ← takeOk (cacheOwner src e) | none
  let ⟨g,hg⟩ ← takeOk (geometry src e n rt)
  let ⟨x,hx⟩ ← takeOk (assignments src e n g)
  let ⟨old,hv⟩ ← takeOk (view src)
  let ⟨before,hb⟩ ← takeOk (old.noteMeanings src)
  let ⟨v,hm⟩ ← takeOk (table src x.val)
  let p ← originalPlacement src x.val old v g rt before
  if h : n ≠ 0 ∧ 64 ≤ src.size ∧ Licensed src x.val [] ∧ before.size ≠ g.phdrs.size then
    have sz : (retainedFromOriginal g before).size=g.phdrs.size := by simpa [retainedFromOriginal] using p.extent
    return ⟨n,rt,g,x,old,v,before,retainedFromOriginal g before,hOwner,h.1,hg,hx,h.2.1,h.2.2.1,hv,hb,hm,
      p.groups h.2.2.1 hm,sz,p.clear,(by
        apply List.all_eq_true.mpr
        intro pair mem
        rcases pair with ⟨val,i⟩
        cases hr : rt.any (·.segment == i)
        · obtain ⟨o,ho,ov⟩ := p.align _ mem hr
          dsimp only at ov ho
          simpa only [hr,Bool.false_or,ho,Option.any_some,beq_iff_eq] using ov
        · simp [hr]),(fun eq => h.2.2.2 (eq.trans sz)),p.cache_absent h.2.2.1⟩
  none

end Patchelf.Elf.ResolutionCache.Phases
#print axioms Patchelf.Elf.ResolutionCache.Phases.sourceReady
