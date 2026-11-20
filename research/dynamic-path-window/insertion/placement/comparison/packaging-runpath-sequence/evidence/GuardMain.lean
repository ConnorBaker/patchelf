import PackagingRunpath
open ElfDenotation Growth LocalRoles RoleCore
instance : RelocationNames.QueryPolicy := RelocationNames.aarch64Names
def main (args : List String) : IO Unit := do
  let src := Buffer.ofByteArray (← IO.FS.readBinFile args[0]!)
  let bs := args[1]!.toUTF8.data.toList
  if h : ∀ b ∈ bs, b≠0 then
    let text : Text := ⟨bs,h⟩
    let p ← IO.ofExcept (RelocationNames.prepare src)
    let ranges := RelocationNames.freshRanges p text
    IO.println s!"fresh ranges={repr ranges}"
    IO.println s!"query/name clear={RelocationNames.clear p ranges}"
    IO.println s!"eager permit={EagerVersym.permits p.roles ranges}"
    match EagerVersym.queries p.roles with
    | .error e => IO.println s!"eager query refusal={e}"
    | .ok _ => IO.println "eager queries elected"
    match PackageVersions.captureAt src p.input with
    | .error e => IO.println s!"GNU capture refusal={e}"
    | .ok data =>
      IO.println s!"GNU safe={PackageVersions.safe p.input data ranges}"
      IO.println s!"SHT clear={PackageVersions.clear [PackageVersions.shtRange p.input] ranges}"
      IO.println s!"Need clear={PackageVersions.pairPermits PackageNeed.permits data.1 ranges}"
      IO.println s!"Def clear={PackageVersions.pairPermits PackageDefinition.permits data.2 ranges}"
  else throw (IO.userError "NUL")
