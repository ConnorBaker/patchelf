import Shared
import Law
open Patchelf.Elf
set_option linter.unusedSimpArgs false
namespace Patchelf.Elf.ClassView
theorem symbolReader_eq (v : View) (src : ByteArray) (layers : List LoadPages) (addr : Nat)
    (f : Format) (pool : ByteArray) (first : Option Nat) :
    readSymbolPrefix v src layers addr f pool (symbolPrefix v src layers addr f pool first) =
    (fun n => do StoredRunpath.names f (← v.runtimeBytes (some layers) src addr n) pool) := by
  funext n
  cases first with
  | none => rfl
  | some big =>
    cases h : v.runtimeOrigin (some layers) src addr big with
    | error e => simp [symbolPrefix,readSymbolPrefix,h,Except.toOption]
    | ok area =>
      cases area with | mk off len =>
      by_cases valid : len = big ∧ off+len ≤ src.size
      · obtain ⟨rfl,fit⟩ := valid
        cases parsed : StoredRunpath.names f ((Span.mk off len).bytes src) pool with
        | error e => simp [symbolPrefix,readSymbolPrefix,h,parsed,Span.within,fit,Except.toOption]
        | ok names =>
          simp only [symbolPrefix,h,parsed,Except.toOption,Span.within,fit,decide_true,Bool.not_true,
            beq_self_eq_true,bne_self_eq_false,Bool.false_or, Bool.false_eq_true, ↓reduceIte,
            Option.bind_eq_bind, Option.bind_some, Option.pure_def]
          by_cases eq : n=len
          · subst n; simp [readSymbolPrefix,View.runtimeBytes,h,parsed,bind,Except.bind,Pure.pure,Except.pure]
          · by_cases same : n ≤ len ∧ ((v.runtimeOrigin (some layers) src addr n).toOption.map (fun s => (s.pos,s.len))) = some (off,n)
            · obtain ⟨le,yes⟩ := same
              cases h' : v.runtimeOrigin (some layers) src addr n with
              | error e => simp [h',Except.toOption] at yes
              | ok a =>
                rw [h'] at yes
                obtain ⟨ao,al⟩ := a
                obtain ⟨ha,hb⟩ := Prod.mk.inj (Option.some.inj yes)
                change ao = off at ha; change al = n at hb
                subst ao; subst al
                have projected := Prefix.namesPrefix f src pool off n len le fit parsed
                simp [readSymbolPrefix,eq,le,h',View.runtimeBytes,Except.toOption,bind,Except.bind,Pure.pure,Except.pure,Span.bytes] at projected ⊢
                exact projected.symm
            · simp only [and_self, ↓reduceIte,readSymbolPrefix,beq_iff_eq,eq,same, Bool.false_eq_true]; rfl
      · simp [symbolPrefix,readSymbolPrefix,h,valid,Except.toOption]
end Patchelf.Elf.ClassView
