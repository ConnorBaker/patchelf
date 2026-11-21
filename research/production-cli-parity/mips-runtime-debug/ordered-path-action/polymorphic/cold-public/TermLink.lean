import Lean
open Lean
private def openAt (dir : String) (sdk : SearchPath) (extra : Bool) : IO Environment := do
  searchPathRef.set (System.FilePath.mk dir :: sdk)
  importModules (#[{module := `PreviousTransfer}] ++ (if extra then #[{module := `Adapters}] else #[])) {}
private def trName (n : Name) :=
  if n == `Patchelf.Elf.ClassView.setPathRefs.match_1 then `Patchelf.Elf.ClassView.checkPathRoleRequest.match_1
  else if n == `Patchelf.Elf.ClassView.checkPathRoleRequest.match_1 then `Patchelf.Elf.ClassView.checkPathRoleRequest.match_3
  else if n == `Patchelf.Elf.ClassView.checkPathRoleRequest.match_3 then `Patchelf.Elf.ClassView.checkPathRoleRequest.match_5
  else (n.replacePrefix `Patchelf.Elf.ClassView.setPathRefs `Patchelf.Elf.ClassView.oldPathAction).replacePrefix
    `Patchelf.Elf.ClassView.mipsGrowthVersions `Patchelf.Elf.ClassView.originalGrowthVersions
private def tr (e : Expr) := e.replace fun
  | .const n ls => let name := trName n; if name == n then none else some (.const name ls)
  | _ => none
private def agree (b : Environment) (x y : Expr) : Bool :=
  x == y || (Kernel.check b {} x).isOk && (Kernel.check b {} y).isOk && Kernel.isDefEqGuarded b {} x y
private def walk (a b : Environment) (root : Name) : IO Unit := do
  let mut todo := [root]
  let mut seen : NameSet := {}
  let mut changed := 0
  repeat
    let n::tail := todo | break
    todo := tail
    if seen.contains n then continue
    seen := seen.insert n
    let some l := a.find? n | throw (IO.userError s!"old missing {n}")
    let some r := b.find? (trName n) | throw (IO.userError s!"new missing {n} mapped to {trName n}")
    let mapped := l.getUsedConstantsAsSet.toList.any fun k => trName k != k
    unless !mapped && l.type == r.type && l.value? true == r.value? true && l.levelParams==r.levelParams do
      let sameT := agree b (tr l.type) r.type
      let sameV := match l.value? true,r.value? true with
        | some x,some y => agree b (tr x) y
        | none,none => true
        | _,_ => false
      unless sameT && sameV && l.levelParams==r.levelParams do
        throw (IO.userError s!"mismatch {n} → {trName n} type={sameT} value={sameV} levels={l.levelParams==r.levelParams}")
      IO.println s!"compatible {n}"
      changed := changed+1
    todo := l.getUsedConstantsAsSet.toList ++ todo
  IO.println s!"{root} total={seen.size} checked changed={changed}"
def main (argv : List String) : IO Unit := do
  let [src,dst] := argv | throw (IO.userError "source selected")
  initSearchPath (← findSysroot)
  let sdk ← searchPathRef.get
  let a ← openAt src sdk false
  let b ← openAt dst sdk true
  for n in [`Patchelf.Research.Growth.Previous.file,`Patchelf.Research.Growth.verifiedFile] do walk a b n
