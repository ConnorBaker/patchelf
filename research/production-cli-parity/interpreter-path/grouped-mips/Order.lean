import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.CLI

/-- With the identity continuation, all results and error diagnostics coincide
with the previous standalone interpreter growth branch. -/
theorem standalone (v : ClassView.View) (input requested : ByteArray) (page : Nat) (keep : Bool) :
    growInterpreterWith v input requested page keep = (do
      let pages ← ClassView.interpreterWorlds v input
      let out ← ClassView.growInterpreter v input requested page keep
      let available ← ClassView.interpreterWorlds (← ClassView.view out) out
      ClassView.need (pages.all available.contains) "interpreter lost a supported LOAD page size"
      return out) := by
  unfold growInterpreterWith
  cases h : ClassView.interpreterWorlds v input <;>
    cases g : ClassView.growInterpreter v input requested page keep <;> rfl

/-- The command checks the original page worlds against the result of editing
the particular intermediate returned by actual interpreter placement. -/
theorem composed (v : ClassView.View) (src ip : ByteArray) (page : Nat) (keep : Bool)
    (edit : ByteArray → Except String ByteArray) (mid dst : ByteArray) (endView : ClassView.View)
    (ps qs : List Nat) (hp : ClassView.interpreterWorlds v src = .ok ps)
    (hg : ClassView.growInterpreter v src ip page keep = .ok mid) (he : edit mid = .ok dst)
    (hv : ClassView.view dst = .ok endView) (hq : ClassView.interpreterWorlds endView dst = .ok qs)
    (cover : ps.all qs.contains = true) : growInterpreterWith v src ip page keep edit = .ok dst := by
  simp [growInterpreterWith, hp, hg, he, hv, hq, cover, ClassView.need, Bind.bind, Except.bind,
    Pure.pure, Except.pure]
#print axioms standalone
#print axioms composed
