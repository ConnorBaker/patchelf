import CheckedGapInsertion
import Lean
open ElfDenotation Growth LocalRoles RoleCore DirectBoundary

def main (args : List String) : IO Unit := do
  let [input,output] := args | throw (IO.userError "INPUT RAW-OUTPUT")
  let src := Buffer.ofByteArray (← IO.FS.readBinFile input)
  let path : Text := ⟨[47,101,120,97,109,112,108,101], by decide⟩
  let inspect : Except String (Buffer × List String) := do
    let a ← readBoundary src
    let w ← InsertionContext.watch src a
    let old ← InsertionContext.observe src a w
    let dst ← GapInsertion.construct src a .runpath path
    let b ← readBoundary dst
    let new ← InsertionContext.observe dst b w
    let gn := (GNURoleQuery.comparison a.hash b.hash (GNURoleQuery.roles a.image) (GNURoleQuery.roles b.image)).toOption.isSome
    let ord := CheckedGapInsertion.entries b.image ==
      DirectSpecification.pathMeaning (some (.runpath,path)) (CheckedGapInsertion.entries a.image)
    return (dst,[s!"watch address {w.address} size {w.size} equal {old.watched == new.watched}",
      s!"ordered {ord} queries {gn} file size {src.size == dst.size}",
      s!"needs {a.image.versions.map SharedFormat.Versions.NeedRecord.meaning == b.image.versions.map SharedFormat.Versions.NeedRecord.meaning}",
      s!"defs {a.definitions.map SelectedVersionDefinitions.meaning == b.definitions.map SelectedVersionDefinitions.meaning}",
      s!"code {old.code == new.code} page contexts {old.pages == new.pages}"])
  match inspect with
  | .error e => throw (IO.userError e)
  | .ok (dst,lines) =>
    IO.FS.writeBinFile output dst.toByteArray
    lines.forM IO.println
