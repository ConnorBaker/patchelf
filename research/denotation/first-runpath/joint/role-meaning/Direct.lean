import ElfInput
open PackageBinding

/-- Order of private directories for a direct main-executable dependency on this glibc profile. -/
def directories (legacy : Bool) (embedded environment : List Name) :=
  if legacy then embedded ++ environment else environment ++ embedded

def directView (environment : List Name) (input : Bool × Package) :=
  setRunpath (directories input.1 input.2.runpath environment) input.2

def directBinding (w : World obj val) (environment : List Name) (input : Bool × Package) :=
  interpret w (directView environment input)

theorem bindingsOfAvailable {w : World obj val} {input : Bool × Package}
    (h : Available w (directView environment input) ids final calls) :
    directBinding w environment input = .ok (input.2.imports.map calls) := interprets h

theorem spellingLosesOrder {a b : Name} (different : a ≠ b) :
    ¬ ∃ spelling : List Name → List Name, ∀ legacy, spelling [a] = directories legacy [a] [b] := by
  rintro ⟨_, h⟩
  exact different (List.cons.inj ((h true).symm.trans (h false))).1
