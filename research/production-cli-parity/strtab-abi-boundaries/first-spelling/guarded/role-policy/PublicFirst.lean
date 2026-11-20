import Patchelf.CLI
namespace Patchelf.CLI
open Patchelf.Elf

theorem firstPublished (opts : Options) (input out path : ByteArray) (e : ElfFile)
    (first : (e.dynstr.any (·.bytes.isEmpty) ||
       (e.dynamic.getD #[]).any (fun row => row.tag == .strsz && row.value == 0)) = true)
    (absent : (e.dynamic.getD #[]).filter (·.isRpathish) = #[])
    (success : replacePathRowsBytes opts input e path = .ok (.bytes out)) :
    ∃ policy, firstPathMeaning input none = .ok policy ∧
      firstPathMeaning out (some (if opts.forceRpath then 15 else 29, path)) = .ok policy := by
  unfold replacePathRowsBytes at success
  simp only [first, if_true, absent] at success
  cases hs : firstPathMeaning input none with
  | error why => simp [hs, Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map] at success
  | ok policy =>
    refine ⟨policy,rfl,?_⟩
    simp [hs, Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map] at success
    repeat' split at success <;> try contradiction
    all_goals
      simp only [pure, Except.pure, Except.ok.injEq, RunResult.bytes.injEq] at success
      subst_vars
      simp_all
      rename_i mapped
      split at mapped <;> simp_all
end Patchelf.CLI
#print axioms Patchelf.CLI.firstPublished
