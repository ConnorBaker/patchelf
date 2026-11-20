import Patchelf.CLI.RenameNames
import Patchelf.Elf.Parser

open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI

namespace RenameDesignation

/-- Exact core spelling of Mathlib's Function.FactorsThrough. -/
def FactorsThrough {α β γ : Sort _} (g : α → γ) (f : α → β) : Prop :=
  ∀ ⦃a b⦄, f a = f b → g a = g b

/-- An explicit interpreter is executable; fiber constancy alone is a proposition. -/
theorem composition {α β γ : Type} (observe : α → β) (interpret : β → γ) :
    FactorsThrough (interpret ∘ observe) observe :=
  fun _ _ h => congrArg interpret h

def renameTexts (rename : ByteArray → ByteArray) (names : DeclaredSymbolNames) :
    DeclaredSymbolNames := names.map (·.map (Option.map rename))

def renameMeaning (rename : ByteArray → ByteArray) (names : PathSymbolNames) : PathSymbolNames :=
  (renameTexts rename names.1,
    names.2.map fun (page, roles) => (page, roles.map (renameTexts rename)))

/-- A uniform name request really does descend to the actual names-only observer. -/
theorem uniform_names (rename : ByteArray → ByteArray) :
    FactorsThrough
      (fun src => (pathSymbolNames src).map (Option.map (renameMeaning rename)))
      pathSymbolNames :=
  fun _ _ h => congrArg (fun (x : Except String (Option PathSymbolNames)) =>
    x.map (Option.map (renameMeaning rename))) h

/-- A pair with the same observation and different goals refutes descent. -/
theorem obstructed {α β γ : Type} (observe : α → β) (goal : α → γ) (a b : α)
    (same : observe a = observe b) (different : goal a ≠ goal b) :
    ¬ FactorsThrough goal observe :=
  fun factor => different (factor same)

def actualGoal (src : ByteArray) : Except String (Option PathSymbolNames) := do
  let parsed ← (parse src).mapError (fun e => s!"parse: {repr e}")
  let some after ← (renamedSymbols parsed.elf [("stub", "swap")]).mapError CliError.message
    | throw "no rename"
  renameNamesGoal src parsed.elf after

end RenameDesignation

open RenameDesignation in
def main (args : List String) : IO Unit := do
  let [left, right] := args | throw (IO.userError "LEFT RIGHT")
  let a ← IO.FS.readBinFile left
  let b ← IO.FS.readBinFile right
  let oa ← IO.ofExcept (pathSymbolNames a)
  let ob ← IO.ofExcept (pathSymbolNames b)
  let ma ← IO.ofExcept (pathNameRoles a)
  let mb ← IO.ofExcept (pathNameRoles b)
  let ga ← IO.ofExcept (RenameDesignation.actualGoal a)
  let gb ← IO.ofExcept (RenameDesignation.actualGoal b)
  IO.println s!"full_name_roles_equal={ma == mb}"
  IO.println s!"source_names_equal={oa == ob}"
  IO.println s!"source_names_success={oa.isSome && ob.isSome}"
  IO.println s!"goals_success={ga.isSome && gb.isSome}"
  IO.println s!"goals_equal={ga == gb}"
  let rename := fun b : ByteArray => if b == "stub".toUTF8 then "swap".toUTF8 else b
  let uniform := oa.map (RenameDesignation.renameMeaning rename)
  IO.println s!"shared_goal_equals_uniform={ga == uniform}"
  IO.println s!"copied_goal_equals_uniform={gb == uniform}"
  IO.println s!"declared_goals_equal={ga.map Prod.fst == gb.map Prod.fst}"
  IO.println s!"runtime_goals_equal={ga.map Prod.snd == gb.map Prod.snd}"
  unless oa.isSome && ob.isSome && ga.isSome && gb.isSome &&
      oa == ob && ma == mb && ga != gb && ga == uniform && gb != uniform do
    throw (IO.userError "factorization counterexample failed")
