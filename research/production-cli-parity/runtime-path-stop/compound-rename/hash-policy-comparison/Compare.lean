import Patchelf.CLI.Flags
import CommonSysv
open Patchelf Patchelf.CLI Patchelf.Elf ClassView
def main (args : List String) : IO UInt32 := do
  let [input,output] := args | return 2
  let src ← IO.FS.readBinFile input
  let opts : Options := {}
  let temporary := output ++ ".removed"
  let rc ← runFlags ["--remove-rpath","--output",temporary,input]
  unless rc == 0 do throw (IO.userError "ordinary removal failed")
  let removed ← IO.FS.readBinFile temporary
  let e ← IO.ofExcept ((parse removed).mapError parseErrorMessage)
  let some after ← IO.ofExcept ((renamedSymbols e.elf [("stub","changed")]).mapError CliError.message) | return 3
  let shared ← IO.ofExcept (commonSysvRename after)
  let out := encodeEditWith opts.pageSize e.elf shared
  IO.ofExcept (validateBytes out |>.mapError (fun e => reprStr e))
  let some source ← IO.ofExcept (pathNameSource src) | return 4
  let some target ← IO.ofExcept (pathNameSource out) | return 5
  let expected ← IO.ofExcept (renamedRoleNames src source e.elf after)
  let flatten := fun (m : PathSymbolNames) =>
    (m.1,m.2.map fun (page,roles) => (page,roles.map fun (rs : DeclaredSymbolNames) =>
      rs.foldl (fun (a b : Array (Option ByteArray)) => if a.size ≥ b.size then a else b) #[]))
  unless flatten target.meaning.symbols == flatten expected && target.meaning == target.meaning.withoutPaths do
    throw (IO.userError "wrong requested names/path")
  unless (target.meaning.withoutPaths.linked,target.meaning.withoutPaths.worlds) ==
      (source.meaning.withoutPaths.linked,source.meaning.withoutPaths.worlds) do
    throw (IO.userError "changed retained strings")
  let old ← IO.ofExcept (source.queryRoles src)
  let qs ← IO.ofExcept (target.queryRoles out)
  for role in old do
    let some name := role.names[1]?.bind id | throw (IO.userError "missing original name")
    let requested := if role.declaration.isSome then "changed".toUTF8 else name
    let actual := [role.refs[1]!]
    if role.declaration.isNone then
      unless (← IO.ofExcept (role.answers name)) == actual do
        throw (IO.userError "runtime source query was not live")
    let key := (role.key.1,role.key.2.1)
    let candidates := qs.filter fun r => (r.key.1,r.key.2.1) == key
    unless !candidates.isEmpty do throw (IO.userError "lost query role")
    for next in candidates do
      unless (← IO.ofExcept (next.answers requested)) == actual do
        throw (IO.userError "changed query ABI answer")
  IO.FS.writeBinFile output out
  IO.println s!"{old.size} original query roles; linked changed and runtime original answers retained"
  return 0
