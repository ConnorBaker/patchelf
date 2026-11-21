import Patchelf.CLI.Flags
open Patchelf Elf ClassView CLI
namespace VersionScope

def demands (src : ByteArray) : Except String (List (List PathVersionNeeds.Demand)) := do
  let v ← view src
  let some pages := v.i386Pages src | throw "missing pages"
  (← v.i386ProgramRoles src pages).mapM fun origin => do
    let (_,rows) ← v.mappedDynamic src pages origin
    let (_,pool) ← v.mappedPool src pages rows
    PathVersionNeeds.role src v ⟨⟨0,0⟩,origin,pages,rows,pool,#[],#[],#[]⟩

def main (args : List String) : IO Unit := do
  let src ← IO.FS.readBinFile args[0]!
  let out ← IO.FS.readBinFile args[1]!
  let a ← IO.ofExcept (i386Imports src)
  let b ← IO.ofExcept (i386Imports out)
  let old ← IO.ofExcept (demands src)
  let new ← IO.ofExcept (demands out)
  let same := a==b
  let eqDemand := old==new
  let projection := fun (r : PathVersionNeeds.Imports) => r.toList.map fun (table,kind,ordinal,imp) =>
    (table,kind,ordinal,String.fromUTF8! imp.name,match imp.binding with
    | .exact raw _ => s!"raw{raw}"
    | .imported req => s!"{String.fromUTF8! req.provider}/{String.fromUTF8! req.names.1}/{req.hash}")
  IO.println s!"imports={same} demands={eqDemand} {repr (b.map projection)}"
  let auxText := fun (x : Nat × Nat × Nat × ByteArray) => (x.1,x.2.1,x.2.2.1,x.2.2.2.data.toList)
  let demandText := fun (d : PathVersionNeeds.Demand) => (d.1.data.toList,d.2.1,d.2.2.map auxText)
  if !eqDemand then
    IO.println s!"requirements {repr (old.map (·.map demandText))} => {repr (new.map (·.map demandText))}"
  unless same==(args[2]! == "yes") && eqDemand==(args[3]! == "yes") do throw (IO.userError "observer mismatch")
end VersionScope
def main := VersionScope.main
