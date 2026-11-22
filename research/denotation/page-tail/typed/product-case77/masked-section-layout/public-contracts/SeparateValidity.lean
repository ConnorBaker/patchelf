import WireValidation
import Patchelf.CLI.Flags
open Patchelf Elf ClassView CLI MappedPathSet Research.ProductionInsertion
namespace SeparateValidity
attribute [local irreducible] ResolutionCache.cacheOwner validateBytes parse validateImageSections
  pathNameSource MappedPathSet.check MappedPathSet.cleanup MappedPathSet.acceptElected
  ResolutionCache.prepareEdit moveOrdinaryPoolUsing placedPathPool keepsPathSuffix
private theorem success {x : Except ε α} {k : α → Except ε β}
    (h : (x >>= k) = .ok b) : ∃ a, x = .ok a ∧ k a = .ok b := by
  cases x with | error => contradiction | ok a => exact ⟨a,rfl,h⟩

theorem moveValid {place : PathNameSource → Except String ByteArray}
    (h : moveOrdinaryPoolUsing src e raw place grow = .ok result) :
    validateBytes result = .ok () := by
  unfold moveOrdinaryPoolUsing at h
  iterate 3 obtain ⟨_,_,h⟩ := success h
  obtain ⟨_ | source,_,h⟩ := success h
  · cases h
  obtain ⟨_,_,h⟩ := success h
  obtain ⟨candidate,_,h⟩ := success h
  obtain ⟨_ | target,_,h⟩ := success h
  · cases h
  iterate 2 obtain ⟨_,_,h⟩ := success h
  obtain ⟨out,_,h⟩ := success h
  obtain ⟨_,_,h⟩ := success h
  obtain ⟨pe,parsed,h⟩ := success h
  obtain ⟨u,valid,h⟩ := success h
  obtain ⟨_,_,h⟩ := success h
  cases h
  cases p : parse result with
  | error => rw [p] at parsed; cases parsed
  | ok actual =>
    rw [p] at parsed
    cases parsed
    rw [validateBytes_of_parse p]
    cases v : validateImageSections result pe.elf with
    | error => rw [v] at valid; cases valid
    | ok a => cases a; rfl

private theorem passThrough (h : MappedPathSet.check src s raw f proposed empty = .ok actual) :
    actual = proposed := by
  unfold MappedPathSet.check at h
  cases g : checkedCandidate src s raw f proposed empty with
  | error => rw [g] at h; cases h
  | ok v =>
    rw [g] at h
    cases h
    unfold checkedCandidate at g
    obtain ⟨_,_,g⟩ := success g
    obtain ⟨⟨_ | t,read⟩,_,g⟩ := success g
    · cases g
    obtain ⟨⟨⟨⟩,proof⟩,_,g⟩ := success g
    cases g
    rfl

theorem separateValid (h : separateOrdinaryPool opts src e raw = .ok actual) :
    IsWireLoadableBytes actual := by
  apply (validateBytes_iff_wire _).mp
  unfold separateOrdinaryPool at h
  dsimp only at h
  split at h
  · obtain ⟨r,m,h⟩ := success h; cases h; exact moveValid m
  · simp only [pure_bind] at h
    obtain ⟨_,_,h⟩ := success h
    obtain ⟨_ | ⟨i,_ | prog⟩,_,h⟩ := success h
    · cases h
    · obtain ⟨⟨clean,remaining,frame⟩,_,h⟩ := success h
      obtain ⟨pe,_,h⟩ := success h
      obtain ⟨out,m,h⟩ := success h
      obtain ⟨_,_,h⟩ := success h
      cases frame <;> dsimp only at h
      case' some => obtain ⟨_,_,h⟩ := success h
      all_goals try simp only [pure_bind] at h
      all_goals obtain ⟨_ | role,_,h⟩ := success h
      all_goals first | cases h | rw [passThrough h]; exact moveValid m
    · cases h
end SeparateValidity
