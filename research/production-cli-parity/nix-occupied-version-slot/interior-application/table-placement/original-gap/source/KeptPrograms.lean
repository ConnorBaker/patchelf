import ProgramPayloads
import FilledWindow
namespace FixedOrigin.Payload
open Patchelf.Elf Patchelf.CLI

private def step (n : Nat) (w : Nat → Nat → ByteArray) (p : ProgramHeader) (acc : Values) :
    Except String (ForInStep Values) := do
  if chosen p then
    let stop := p.offset.val+p.filesz.val
    if stop>n then throw "unbacked program payload"
    return .yield (acc.push (p.type.raw,p.flags,w p.offset.val stop))
  return .yield acc

private theorem steps (n : Nat) (w : Nat → Nat → ByteArray) (t : ElfFile) :
    collect n w t = forIn t.phdrs.toList #[] (step n w) := by
  rw [Array.forIn_toList]
  unfold collect step
  simp only [bind_pure]
  congr 1

private theorem loop_eq (n : Nat) (w z : Nat → Nat → ByteArray) (ps : List ProgramHeader) (acc : Values)
    (h : ∀ p ∈ ps, chosen p=true → p.offset.val+p.filesz.val≤n →
      w p.offset.val (p.offset.val+p.filesz.val) = z p.offset.val (p.offset.val+p.filesz.val)) :
    forIn ps acc (step n w) = forIn ps acc (step n z) := by
  induction ps generalizing acc with
  | nil => rfl
  | cons p rest ih =>
    rw [List.forIn_cons,List.forIn_cons]
    have same : step n w p acc = step n z p acc := by
      unfold step
      split
      · rename_i use
        dsimp only
        split
        · rfl
        · rename_i fit
          rw [h p (by simp) use (by omega)]
      · rfl
    rw [same]
    congr 1
    funext next
    cases next with
    | done => rfl
    | yield a => exact ih a (fun q hq => h q (by simp [hq]))

def ClearPrograms (t : ElfFile) (p n : Nat) : Prop :=
  ∀ i : Fin t.phdrs.size, chosen t.phdrs[i] = true →
    Separate p n t.phdrs[i].offset.val t.phdrs[i].filesz.val

instance : Decidable (ClearPrograms t p n) := by unfold ClearPrograms; infer_instance

theorem filled (src dst : ByteArray) (t : ElfFile) (p n : Nat) (s : p+n≤src.size)
    (d : p+n≤dst.size) (apart : ClearPrograms t p n) :
    pathProgramPayloads (src.copySlice p dst p n) t = pathProgramPayloads dst t := by
  rw [actual,actual,fill_size s d,steps,steps]
  apply loop_eq
  intro q mem wanted fit
  obtain ⟨i,hi,eq⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp mem)
  subst q
  exact fill_window s d fit (apart ⟨i,hi⟩ wanted)

end FixedOrigin.Payload
#print axioms FixedOrigin.Payload.filled
