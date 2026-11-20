import Direct
open Patchelf.Elf ClassView MappedPathSet StoredNeeded
namespace CountedStored
def require (P : Prop) [Decidable P] : Except String (PLift P) :=
  if h : P then .ok ⟨h⟩ else .error "unsatisfied source resource"
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
attribute [local irreducible] rawSpelling prepare pathNameSource
def existing (src raw : ByteArray) (force : Bool) :
    Except String { result : PathNameSource × Words //
      pathNameSource src = .ok (some result.1) ∧
      rawSpelling src result.1 raw force = .ok (emit src result.2) ∧
      src ≠ emit src result.2 } := do
  let ⟨rs,hr⟩ ← marked (pathNameSource src)
  let ⟨s,hs⟩ ← StoredNeeded.stored rs
  let ⟨ha⟩ ← require ((supported s && bounded s) = true)
  let ⟨entries,he⟩ ← marked (pools src s)
  let ⟨ws,hw⟩ ← marked (originals s raw entries)
  let tag := if force then 15 else 29
  let ⟨p₀,p0⟩ ← marked (prepare src s tag false)
  let ⟨license⟩ ← require (Licensed src ws p₀.reads)
  let ⟨same⟩ ← require (Licensed src ws [⟨0,src.size⟩])
  let ⟨p,hp⟩ ← marked (prepare src s tag true false)
  let ⟨sites,hsites⟩ ← marked (elected p raw)
  let ⟨site,first⟩ ← StoredNeeded.stored sites[0]?
  let picked := sites.toList.map fun x => (x,x.old)
  let text := raw.extract 0 (raw.data.findIdx (· == 0))
  let ⟨fit⟩ ← require (picked.all (fun (site,i) =>
    PathIndex.fits sites text site.field site.old #[] && i == site.old) = true)
  let ⟨final⟩ ← require (Licensed src (PathIndex.words p.format picked ++ p.fixed) p.reads)
  have resources : PathIndex.Resources p.format src text sites (fun _ => true) picked p.fixed p.reads := by
    refine ⟨⟨by simp [picked,List.map_map,Function.comp_def],?_⟩,final⟩
    intro x i h
    obtain ⟨yes,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp fit (x,i) h)
    exact ⟨Or.inl ⟨yes,eq_of_beq old⟩,fun _ => rfl⟩
  have selected := hr.trans (congrArg Except.ok hs)
  let ws := PathIndex.words p.format picked ++ p.fixed
  let ⟨diff,found⟩ ← StoredNeeded.stored (ws.find? fun (cell,bytes) => cell.bytes src != bytes)
  have changed : src ≠ emit src ws := by
    obtain ⟨a,b⟩ := diff
    have before : a.bytes src ≠ b := by simpa only [bne_iff_ne] using List.find?_some found
    have after := emit_word final (List.mem_of_find?_eq_some found)
    exact fun eq => before (eq ▸ after)
  return ⟨(s,PathIndex.words p.format picked ++ p.fixed),selected,
    direct selected ha he hw p0 license same hp hsites first resources, changed⟩
end CountedStored
#print axioms CountedStored.existing
