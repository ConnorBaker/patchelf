import BindingTarget
import ProjectChangedFile
open Patchelf.Elf ClassView StoredNeeded MappedRequirements NeededReplacement VersionReference
namespace MixedStorage
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
deriving instance DecidableEq, ReflBEq, LawfulBEq for MappedVersym.Lookup
deriving instance ReflBEq, LawfulBEq for Span
theorem ordinalMismatch {s t : Source}
    (bad : Mixed.atOrdinal s names r i ≠ Mixed.atOrdinal t [] r i) :
    (s.objectData == t.objectData && rolesMeaning s.view.format s.roles names == rolesMeaning t.view.format t.roles []) = false := by
  cases h : (s.objectData == t.objectData && rolesMeaning s.view.format s.roles names == rolesMeaning t.view.format t.roles []) with
  | false => rfl
  | true =>
    have h := (Bool.and_eq_true_iff.mp h).2
    change ((_ && (_ && (_ && _))) = true) at h
    simp only [Bool.and_eq_true] at h
    apply False.elim
    apply bad
    unfold Mixed.atOrdinal
    have a : (s.meaning names).2.2.2.2.2 = (t.meaning []).2.2.2.2.2 := eq_of_beq h.2.2.2
    rw [a]

def rawBasis (ps : List Names) (r : Role) :=
  (r.requirements.map (fun e => (rename ps e.provider,e.requirement)),
   r.definitions.map MappedDefinitions.Entry.meaning, r.symbols.exports,
   !(r.dynamic.2.any (·.1 == 0x6ffffffc)),
   r.symbols.table?.map (fun t => (t.symbols,t.indices)))
private theorem normalizedSlots (r : Role) (ps : List Names) :
    slots (r.requirements.map fun e => (e.provider,e.requirement.2)) ps =
    slots ((rawBasis ps r).1.map fun (p,q) => (p,q.2)) [] := by
  simp [rawBasis,slots,List.map_map,List.flatMap_map,Function.comp_def,rename]
theorem sameFromBasis (s t : Source) (fmt : s.view.format = t.view.format)
    (objects : s.objectData = t.objectData)
    (raw : s.roles.map (rawBasis names) = t.roles.map (rawBasis [])) :
    (s.objectData == t.objectData && rolesMeaning s.view.format s.roles names == rolesMeaning t.view.format t.roles []) = true := by
  let calcBindings := fun z : List (ByteArray × Nat × List Auxiliary) × List ((Nat × Nat × Nat × Nat) × ByteArray) × (MappedVersym.Lookup × ByteArray × Array (Option ByteArray) × Array (Span × ByteArray)) × Bool × Option (ByteArray × ByteArray) =>
    z.2.2.2.2.map fun (syms,ids) => bindings t.view.format (z.1.map (fun a : ByteArray × Nat × List Auxiliary => (a.1,a.2.2))) [] z.2.2.2.1 ⟨⟨0,0⟩,syms,#[],ids⟩
  have decompose (rs : List Role) (ps : List Names) :
      rolesMeaning t.view.format rs ps =
      ((rs.map (rawBasis ps)).map Prod.fst,(rs.map (rawBasis ps)).map (·.2.1),
       (rs.map (rawBasis ps)).map (·.2.2.1),(rs.map (rawBasis ps)).map calcBindings) := by
    simp only [rolesMeaning,MappedRequirements.meaning,MappedDefinitions.meaning,List.map_map]
    congr 1
    congr 1
    congr 1
    apply List.map_congr_left
    intro r _
    simp only [Function.comp_apply,calcBindings,rawBasis,Option.map_map]
    cases r.symbols.table? with
    | none => rfl
    | some t =>
      simp only [Option.map_some,Function.comp_apply,bindings]
      rw [normalizedSlots r ps]; rfl
  rw [objects,fmt,decompose,decompose,raw]
  simp
end MixedStorage
