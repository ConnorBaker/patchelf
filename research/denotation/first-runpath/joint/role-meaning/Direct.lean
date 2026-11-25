import ElfInput
open PackageBinding

/-- Order of private directories for a direct main-executable dependency on this glibc profile. -/
def directories (legacy : Bool) (embedded environment : List Name) :=
  if legacy then embedded ++ environment else environment ++ embedded

def directView (environment : List Name) (input : Bool × Package) :=
  setRunpath (directories input.1 input.2.runpath environment) input.2

/-- After the explicit searches, only eligible tail sources and permitted default directories are tried. -/
def searchWorld (w : World obj val) (defaults : List Name) (noDefault : Bool) :=
  {w with after := w.after ++ if noDefault then [] else defaults}

def directBinding (w : World obj val) (environment defaults : List Name) (input : Bool × Bool × Package) :=
  interpret (searchWorld w defaults input.1) (directView environment input.2)

theorem bindingsOfAvailable {w : World obj val} {input : Bool × Bool × Package}
    (h : Available (searchWorld w defaults input.1) (directView environment input.2) ids final calls) :
    directBinding w environment defaults input = .ok (input.2.2.imports.map calls) := interprets h

theorem spellingLosesOrder {a b : Name} (different : a ≠ b) :
    ¬ ∃ spelling : List Name → List Name, ∀ legacy, spelling [a] = directories legacy [a] [b] := by
  rintro ⟨_, h⟩
  exact different (List.cons.inj ((h true).symm.trans (h false))).1
