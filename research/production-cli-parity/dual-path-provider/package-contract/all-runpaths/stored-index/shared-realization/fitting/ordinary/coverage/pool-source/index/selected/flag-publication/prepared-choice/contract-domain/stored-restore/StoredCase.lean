import StoredOriginal
import DataRoles
open Patchelf Elf ClassView CLI MappedPathSet PackageRpath.Publication
def main (args : List String) : IO Unit := do
  let [file, dest, request] := args | throw (IO.userError "source destination request")
  let src ← IO.FS.readBinFile file
  let raw := request.toUTF8
  let a := forceArgs raw dest #[file]
  let opts : Options := {forceRpath := true,outputPath := some ⟨dest⟩}
  let pe ← ordinaryPathInput a src
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "source not registered")
  let some chosen := storedMode? src raw pe.elf true | throw (IO.userError "missing stored winner")
  let .ok (.bytes ordinary) := replaceMultiplePathsBytes {forceRpath:=true} src pe.elf raw
    | throw (IO.userError "ordinary writer refused")
  let refs := s.linked.map (fun r => r.strings.filter (fun (tag,_) => pathTag tag))
  let final ← preferredPathOutput a opts src
  IO.println s!"original paths {repr refs}; requested length {raw.size}"
  IO.println s!"ordinary bytes {ordinary.size} equal stored {ordinary==chosen}; preferred equals stored {final==chosen}"
  let some target ← IO.ofExcept (pathNameSource final) | throw (IO.userError "missing restored roles")
  IO.println s!"restored policies equal {policies s == policies target}"
  let partialResult := StoredPolicy.fromOriginal a opts src
  match partialResult with
  | .error e => IO.println ("partial declined: "++e)
  | .ok result => IO.println s!"partial agrees with preferred {result.val==final}"
  match pathOrNeededBytes a opts src final with
  | .error err => IO.println ("publication refused: "++err)
  | .ok (data,subject) =>
    IO.println s!"prepared actual {data==final}, warning {subject==some final}"
    IO.FS.writeBinFile dest data
  let publicDest := dest++".normal"
  let publicArgs := forceArgs raw publicDest #[file]
  flagFile publicArgs {opts with outputPath:=some ⟨publicDest⟩} ⟨file⟩
  IO.println s!"normal file equals preferred {(← IO.FS.readBinFile publicDest)==final}"
