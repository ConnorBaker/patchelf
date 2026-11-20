import PackageVersionRunpath
import QualifyRunpath
open ElfDenotation Growth LocalRoles RoleCore
instance : RelocationNames.QueryPolicy := RelocationNames.aarch64Names

private def load (p : String) : IO Buffer := Buffer.ofByteArray <$> IO.FS.readBinFile p

private def checkedText (arg : String) : IO Text := do
  let chars := arg.toUTF8.data.toList
  if good : ∀ b ∈ chars, b ≠ 0 then return ⟨chars,good⟩
  throw (IO.userError "embedded NUL")

def main (args : List String) : IO Unit := do
  match args with
  | ["set",file,out,value] =>
    let result ← IO.ofExcept (PackageVersionRunpath.set (← load file) (← checkedText value))
    IO.FS.writeBinFile out result.target.toByteArray
    IO.println (repr result.policy)
  | ["ready",branch,file,value] =>
    unless branch=="stored" || branch=="fresh" do throw (IO.userError "expected stored or fresh")
    let _ ← IO.ofExcept (RelocationNames.qualifyWith (← load file) PackageVersionRunpath.permits
      (← checkedText value) (branch=="fresh"))
    IO.println "source Ready"
  | ["compare",a,b] =>
    let x ← IO.ofExcept (PackageVersions.observe (← load a))
    let y ← IO.ofExcept (PackageVersions.observe (← load b))
    IO.println (decide (x=y))
  | ["read",file] =>
    let (needs,defs) ← IO.ofExcept (PackageVersions.observe (← load file))
    let info := (needs.map fun pair => pair.1.map fun x => (x.filename.val.map UInt8.toNat,x.aux.length),
      defs.map fun pair => pair.1.map fun x => (x.index,x.names.map fun name => name.val.map UInt8.toNat))
    IO.println (repr info)
  | _ => throw (IO.userError "set INPUT OUTPUT TEXT | ready stored|fresh INPUT TEXT | compare A B | read INPUT")
