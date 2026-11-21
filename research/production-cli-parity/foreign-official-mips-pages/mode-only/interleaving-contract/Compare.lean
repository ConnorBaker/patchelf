import Patchelf.Elf.MipsRuntime
open Patchelf.Elf Patchelf.Elf.ClassView

def checks (src dst : ByteArray) : Except String (Bool × Bool × Nat) := do
  let sources ← (← view src).mipsRoles src false
  let targets ← (← view dst).mipsRoles dst false
  let req := "$ORIGIN/libs".toUTF8
  let mut old := [← (← view src).dynamicStrings src]
  let mut new := [← (← view dst).dynamicStrings dst]
  for ((p,a),(q,b)) in sources.zip targets do
    unless p == q && a.map Prod.fst == b.map Prod.fst do throw "debugger or page changed"
    old := old ++ a.map Prod.snd
    new := new ++ b.map Prod.snd
  let weak := (checkPathRoleRequest old new (some (29,req)) []).isOk
  let strong := old.map (setPathRefs 29 none) == new
  return (weak,strong,old.length)

def main (args : List String) : IO Unit := do
  let source ← IO.FS.readBinFile args[0]!
  for f in args.drop 1 do
    let x ← IO.ofExcept (checks source (← IO.FS.readBinFile f))
    IO.println (repr x)
