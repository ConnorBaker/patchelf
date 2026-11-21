import Patchelf.Main
import Lean

open Lean Elab Command
deriving instance BEq for Lean.QuotKind
deriving instance BEq for Lean.QuotVal
deriving instance BEq for Lean.InductiveVal

private def agrees (a b : ConstantInfo) : Bool := match a, b with
  | .axiomInfo x, .axiomInfo y => x == y
  | .defnInfo x, .defnInfo y =>
    x.toConstantVal == y.toConstantVal && x.safety == y.safety && x.value == y.value
  | .thmInfo x, .thmInfo y => x == y
  | .opaqueInfo x, .opaqueInfo y => x == y
  | .quotInfo x, .quotInfo y => x == y
  | .inductInfo x, .inductInfo y => x == y
  | .ctorInfo x, .ctorInfo y => x == y
  | .recInfo x, .recInfo y => x == y
  | _, _ => false

private def deps (a : ConstantInfo) : List Name :=
  a.getUsedConstantsAsSet.toList ++ match a with
  | .recInfo r => r.rules.flatMap (fun rule => rule.ctor :: rule.rhs.getUsedConstants.toList)
  | _ => []

private partial def inspect (before after : Environment) (todo : List Name)
    (seen : NameSet) (changed : List Name) : Except String (NameSet × List Name) := do
  match todo with
  | [] => return (seen, changed)
  | n :: rest =>
    if seen.contains n then return ← inspect before after rest seen changed
    let some a := before.find? n | throw s!"missing original {n}"
    let same := (after.find? n).any (agrees a)
    inspect before after (deps a ++ rest) (seen.insert n) (if same then changed else n :: changed)

run_cmd do
  let some dir ← IO.getEnv "OCCURRENCE_ANCESTOR" | throwError "supply checked ad5f module root"
  let paths ← searchPathRef.get
  let before ← try
    searchPathRef.set (System.FilePath.mk dir :: paths)
    importModules #[{module := `Patchelf.Main}] {}
  finally searchPathRef.set paths
  let (seen, changed) ← ofExcept (inspect before (← getEnv) [`main] {} [])
  logInfo m!"{seen.size} through all original recursor RHSs: {changed}"
