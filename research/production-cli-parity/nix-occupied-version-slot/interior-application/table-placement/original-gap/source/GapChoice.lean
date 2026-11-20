import Patchelf.CLI
import GapModel
open Patchelf Patchelf.Elf Patchelf.CLI Encoder FileTrailer
namespace FixedOrigin
abbrev Payloads := Array (UInt32 × UInt32 × ByteArray)
def gaps (src : ByteArray) (e : ElfFile) := (split src e).holes.filter (hasData src)
def checks (src : ByteArray) (e : ElfFile) (payloads : Payloads) (raw : ByteArray) :=
  (restore src e (split src e) raw).toOption.any fun out =>
    ((gaps src e).all fun r => r.stop ≤ out.size && src.extract r.start r.stop == out.extract r.start r.stop) &&
      (parse out).toOption.any fun p => (pathProgramPayloads out p.elf).toOption == some payloads

abbrev ChoiceMeaning (src : ByteArray) (e : ElfFile) (payloads : Payloads) (raw : ByteArray) :=
  ∃ out p, restore src e (split src e) raw = .ok out ∧ parse out = .ok p ∧
    pathProgramPayloads out p.elf = .ok payloads ∧ ∀ r ∈ gaps src e,
      r.stop ≤ out.size ∧ out.extract r.start r.stop = src.extract r.start r.stop

local instance : LawfulBEq ByteArray := ClassView.byteArrayLawfulBEq
private theorem optional (x : Except ε α) : x.toOption = some y ↔ x = .ok y := by
  cases x <;> simp [Except.toOption]

theorem checks_iff : checks src e payloads raw = true ↔ ChoiceMeaning src e payloads raw := by
  simp only [checks,ChoiceMeaning,Option.any_eq_true,optional,Bool.and_eq_true,
    Array.all_eq_true_iff_forall_mem,decide_eq_true_eq,beq_iff_eq]
  constructor
  · rintro ⟨out,restore,windows,p,read,ps⟩
    exact ⟨out,p,restore,read,ps,fun r h => ⟨(windows r h).1,(windows r h).2.symm⟩⟩
  · rintro ⟨out,p,restore,read,ps,windows⟩
    exact ⟨out,restore,(fun r h => ⟨(windows r h).1,(windows r h).2.symm⟩),p,read,ps⟩

attribute [local irreducible] encodeEditWith preparePathTable encodeWithTable
  restore pathProgramPayloads parse split hasData
set_option linter.unusedSimpArgs false in
theorem chosen (opts : Options) (src : ByteArray) (e edited : ElfFile) (source : Option ByteArray)
    (holes : (gaps src e).isEmpty = false) (read : pathProgramPayloads src e = .ok payloads)
    (plan : preparePathTable opts.pageSize e edited = .ok t)
    (good : ChoiceMeaning src e payloads (encodeBody t)) :
    ChoiceMeaning src e payloads (encodePathEditWith opts src e edited source) := by
  apply checks_iff.mp
  have keep := checks_iff.mpr good
  let prior := encodeEditWith opts.pageSize e edited source
  by_cases first : checks src e payloads prior = true
  · have actual : encodePathEditWith opts src e edited source = prior := by
      unfold checks gaps at first
      unfold gaps at holes
      simp [encodePathEditWith,holes,read,prior] at first ⊢ <;> simp_all
    simpa only [actual] using first
  · have actual : encodePathEditWith opts src e edited source = encodeBody t := by
      unfold checks gaps at first keep
      unfold gaps at holes
      simp only [encodePathEditWith,holes,read,plan,Bool.false_eq_true,↓reduceIte]
      simp [prior] at first keep ⊢ <;> simp_all
    rw [actual]
    exact keep
end FixedOrigin
#print axioms FixedOrigin.chosen
