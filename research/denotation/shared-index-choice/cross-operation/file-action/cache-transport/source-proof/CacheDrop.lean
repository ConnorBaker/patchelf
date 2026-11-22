import PhysicalOwners
import Patchelf.CLI.Flags
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.CLI
namespace Patchelf.Elf.ResolutionCache.Phases
open Projection
abbrev initialPathState (src : ByteArray) (pe : ParsedElf) : FlagFileState := ⟨ProgramEditSource.ofInput src pe,none,none⟩
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
theorem Ready.different (a : Ready src e) : emit src a.x.val ≠ src := by
  intro eq
  have hv : a.v=a.old := by
    have v := a.realize.2.1
    rw [eq,a.source] at v
    exact (Except.ok.inj v).symm
  have same := a.realize.2.2.2
  rw [eq,hv,a.beforeRead] at same
  exact a.changed (congrArg Array.size (Except.ok.inj same))

theorem cache_step (src dst : ByteArray) (before after : ParsedElf) (map : Nat → Except String Nat)
    (diff : (dst == src) = false) (parsed : parse dst = .ok after)
    (reads : pathProgramReads src before.elf = #[]) :
    (ProgramEditSource.ofInput src before).step dst false (some map) = .ok ⟨dst,after,#[],none⟩ := by
  have restore (usable : Bool) (storage : String) :
      restorePathProgramReadsIn #[] after.elf dst usable storage = .ok dst := rfl
  have empty {α : Type} (f : PathProgramRead → Except CliError α) : Array.mapM f #[] = .ok #[] := by simp; rfl
  have input : ProgramEditSource.ofInput src before = ⟨src,before,#[],none⟩ := by simp only [ProgramEditSource.ofInput,reads]
  rw [input]
  unfold ProgramEditSource.step
  simp only [diff,Bool.false_and,Bool.false_eq_true,
    ↓reduceIte,empty,parsed,Except.mapError,Option.isNone_none,beq_self_eq_true,restore,
    bind,Except.bind,pure,Except.pure]

theorem Ready.drop {before after : ParsedElf} (a : Ready src before.elf) (parsed : parse (emit src a.x.val) = .ok after)
    (reads : pathProgramReads src before.elf = #[]) :
    flagDropResolutionCache.run (initialPathState src before) =
      pure ((),⟨⟨emit src a.x.val,after,#[],none⟩,none,some (.common (kept a.after))⟩) := by
  let dst := emit src a.x.val
  have diff : (dst == src) = false := by
    apply Bool.eq_false_iff.mpr; intro eq
    exact a.different (by simpa using eq)
  have step := cache_step src dst before after (transport a.g.indices) diff parsed reads
  have pb {α β : Type} (x : α) (k : α → IO β) : ((pure x : IO α) >>= k) = k x := rfl
  have ioOk {α : Type} (x : α) : IO.ofExcept (Except.ok x : Except String α) = pure x := rfl
  unfold flagDropResolutionCache
  simp only [StateT.run_bind,StateT.run_get,pb]
  dsimp only [initialPathState,ProgramEditSource.ofInput]
  simp only [a.realize.1,ioOk,StateT.run_monadLift]
  funext w
  conv => lhs; whnf
  change (dite ((dst == src && (none : Option ByteArray).isNone) = true) _ _ : FlagRun Unit) _ w = _
  rw [dif_neg (by simp [diff])]
  rw [show (OldSections.Edit.other == .path) = false from rfl]
  dsimp only [ProgramEditSource.ofInput,dst] at step
  dsimp only
  rw [step]
  rfl
end Patchelf.Elf.ResolutionCache.Phases
