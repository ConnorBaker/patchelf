import ScrubRelocations
open Patchelf Elf ClassView Fields
namespace Patchelf.Research.Growth
open DirectRelocations
private def slots : List Slot := [.ident,.kind,.machine,.version,.entry,.phoff,.shoff,.flags,.ehsize,.phentsize,.phnum,.shentsize,.shnum,.shstrndx,.offset,.address,.physicalAddress,.fileSize,.memorySize,.alignment,.name,.link,.info,.entrySize,.tag,.value]
private theorem mem_slots (s : Slot) : s ∈ slots := by cases s <;> decide

private instance : Decidable (untouched a reads i) := by unfold untouched; infer_instance
private instance : Decidable (ReadRight a reads q) := by unfold ReadRight; infer_instance
private def attached (x : Except String α) : Except String {z // x=.ok z} :=
  match x with | .ok z => .ok ⟨z,rfl⟩ | .error e => .error e

def admitScrub (v : View) (src : ByteArray) (rows : Rows) : Except String
    (PLift (∃ clean, mipsPathSource v src false=.ok clean ∧
      v.observeRelocationRows src none rows sample=v.observeRelocationRows clean none rows sample)) := do
  let ⟨(a,reads),ready⟩ ← attached (preflight v src)
  if ph : ∀ i : Fin v.segments.size, ∀ k∈slots, ReadRight a reads (v.format.program.locate k (v.phBase i)) then
    if rs : ∀ q∈supports v src rows, q.pos+q.len≤src.size ∧ ReadRight a reads q then
      return ⟨scrubRelocations v src rows ready (fun i k => ph i k (mem_slots k)) rs⟩
    else throw "selected original relocation bytes are exposed to path cleanup"
  else throw "backing program fields are exposed to path cleanup"
end Patchelf.Research.Growth
