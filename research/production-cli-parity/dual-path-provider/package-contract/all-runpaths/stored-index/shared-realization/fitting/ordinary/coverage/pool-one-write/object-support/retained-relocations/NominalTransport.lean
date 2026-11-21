module
public import Patchelf.Elf.SourceInsertion.Relocations
import all Patchelf.Elf.SourceInsertion.Relocations

@[expose] public section
open Patchelf Elf ClassView DirectRelocations
namespace NominalRelocations

/-- Only the positive spans selected by the original roles need payload transport. -/
theorem transport (v w : View) (src out : ByteArray) (rows : Rows) (fmt : v.format = w.format)
    (reads : ∀ a n, Selected rows a n → v.runtimeBytes none src a n = w.runtimeBytes none out a n) :
    v.observeRelocationRows src none rows sample = w.observeRelocationRows out none rows sample := by
  rw [observe_terms,observe_terms]
  apply loop_congr
  intro ⟨tag,len⟩ hp acc
  simp only [term,fmt]
  cases ha : coord rows tag with
  | error => rfl
  | ok a =>
    cases a with
    | none => rfl
    | some a =>
      cases hn : required rows len with
      | error => rfl
      | ok n =>
        by_cases nz : n=0
        · simp [nz,bind,Except.bind]
        · simp only [bind,Except.bind]
          rw [reads a n ⟨(tag,len),hp,ha,hn,nz⟩]
end NominalRelocations
