module
import all Patchelf.Elf.SourceInsertion.Relocations
public import Patchelf.Elf.SourceInsertion.Relocations
@[expose] public section
open Patchelf.Elf ClassView DirectRelocations
namespace Patchelf.Elf.ResolutionCache.Phases.Relocations

theorem observe (v w : View) (src dst : ByteArray) (r : Rows) (fmt : v.format = w.format)
    (bytes : ∀ a n, Selected r a n → v.runtimeBytes none src a n = w.runtimeBytes none dst a n) :
    v.observeRelocationRows src none r sample = w.observeRelocationRows dst none r sample := by
  rw [DirectRelocations.observe_terms,DirectRelocations.observe_terms]
  apply DirectRelocations.loop_congr
  intro p mem acc
  obtain ⟨tag,len⟩ := p
  simp only [term,fmt]
  cases ha : coord r tag with
  | error => rfl
  | ok x =>
    cases x with
    | none => rfl
    | some a =>
      cases hn : required r len with
      | error => rfl
      | ok n =>
        by_cases zero : n = 0
        · simp [zero,bind,Except.bind]
        · simp only [bind,Except.bind,bytes a n ⟨(tag,len),mem,ha,hn,zero⟩]
end Patchelf.Elf.ResolutionCache.Phases.Relocations
