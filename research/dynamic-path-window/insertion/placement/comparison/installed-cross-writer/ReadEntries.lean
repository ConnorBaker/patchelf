import PathOrderProjection
import RuntimeEntryMeaning

open ElfDenotation Growth DirectSpecification PathOrderProjection LocalRoles RoleCore

private def row (e : EntryMeaning) :=
  toString e.tag ++ "\t" ++ toString e.scalar ++ "\t" ++
    (e.text.map (fun t => String.intercalate "," (t.val.map (toString ·.toNat)))).getD "-"

def main (args : List String) : IO Unit := do
  let oldFile :: path :: outputs := args | throw (IO.userError "SOURCE RUNPATH OUTPUT...")
  let text := path.toUTF8.data.toList
  if clean : ∀ b ∈ text, b ≠ 0 then
    let old ← IO.ofExcept (runtimeEntries (Buffer.ofByteArray (← IO.FS.readBinFile oldFile)))
    let expected := pathMeaning (some (.runpath, ⟨text,clean⟩)) old
    IO.println "expected"
    for e in expected do IO.println (row e)
    for output in outputs do
      IO.println ("file\t" ++ output)
      match runtimeEntries (Buffer.ofByteArray (← IO.FS.readBinFile output)) with
      | .error err => IO.println ("reader-error\t" ++ err)
      | .ok result =>
        let actual := observe result
        let wanted := observe expected
        IO.println s!"ordered\t{decide (result = expected)}"
        IO.println s!"paths\t{decide (actual.1 = wanted.1)}"
        IO.println s!"nonpaths\t{decide (actual.2 = wanted.2)}"
        for e in result do IO.println (row e)
  else throw (IO.userError "NUL in path")
