import Lean.Data.Json
import PackageVersionRunpath

open Lean ElfDenotation Growth LocalRoles RoleCore TypedRelocations
instance : RelocationNames.QueryPolicy := RelocationNames.aarch64Names

private def asBytes (x : Text) := x.val.map UInt8.toNat
private def asName : RoleCore.Name → Option (List Nat)
  | .noName => none
  | .named x => some (asBytes x)

private def asRole (value : Option (Nat × Nat × List (Row .rela))) :=
  value.map fun (addr, size, rows) => (addr, size, rows.map fun (r : Row .rela) =>
    (r.site.toNat, r.rawSymbol.toNat, r.typeCode.toNat, (r.addend : Int64).toInt))

private def report (r : Except String α) (f : α → Json) : Json :=
  match r with
  | .error msg => Json.mkObj [("error",toJson msg)]
  | .ok x => Json.mkObj [("ok",f x)]

private def reads (file : Buffer) := Json.mkObj [
  ("paths", report (RunpathChoice.observe file) (fun (paths,others) => toJson
    (paths.map (fun (k,n) => (k,asBytes n)), others.map fun (k,n) => (k,asBytes n)))),
  ("declared",report (RuntimeSymbolSelection.observeNames file) (fun xs => toJson (xs.map asName))),
  ("geometry",report (RelocationNames.geometry file) (fun (a,b) => toJson (asRole a,asRole b))),
  ("demand",report (RelocationNames.observe file) (fun (a,b) => toJson
    (a.map (fun (n,x) => (n,asName x)), b.map fun (n,x) => (n,asName x)))),
  ("eager",report (EagerVersym.observe file) toJson),
  ("gnu",report (PackageVersions.observe file) (fun (needs,defs) => toJson
    (needs.map (fun (a,b) =>
      let proj := fun (rs : List LocalRoles.VersionNeed.Need) => rs.map fun (r : LocalRoles.VersionNeed.Need) =>
        (asBytes r.filename,r.revision.toNat,r.aux.map fun (v : LocalRoles.VersionNeed.Aux) => (asBytes v.name,v.hash.toNat,v.flags.toNat,v.other.toNat))
      (proj a,proj b)),
     defs.map fun (a,b) =>
      let proj := fun (rs : List SelectedVersionDefinitions.Meaning) => rs.map fun (r : SelectedVersionDefinitions.Meaning) =>
        (r.revision,r.flags,r.index,r.hash,r.names.map asBytes)
      (proj a,proj b))))]

def main (args : List String) : IO Unit := do
  for path in args do
    IO.println (Json.mkObj [("file",toJson path),("reads",reads (Buffer.ofByteArray (← IO.FS.readBinFile path)))]).compress
