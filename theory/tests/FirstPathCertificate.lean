import ElfTheory.FirstPathPublication

/-! From the theory directory, run
`lake env lean --run tests/FirstPathCertificate.lean PATH FILE...`.
The first source-certified LOAD must match the ordinary setter on each fixture. -/

open ElfTheory Editor

/-- Independently run the complete fresh reader on the chosen bytes. -/
private def reread (p : FirstPath.Plan src name) :=
  (Removal.original? p.output true).any (fun f => decide (p.Matches f))

/-- Replay each premise upstream of the final parser. Moving only the section offset must
    disprove the demanded readings. An alternate stop operand can preserve them. -/
private def checkFile (file : String) (name : ByteArray) : IO Unit := do
  let src ← IO.FS.readBinFile file
  let some (o,pool) := FirstPath.original? src name | throw (IO.userError "original election failed")
  unless (Addition.setPath? src name false).isNone do throw (IO.userError "earlier path setter won")
  let len := pool.file.len+name.size+1
  for i in [:o.root.programs.size] do
    let some pos := ExtendedLoad.start? src o.root.programs i pool.alignment len | continue
    let some loc := ExtendedLoad.offer? src o.root.programs i pos len | continue
    let some p := FirstPath.bind? src name o pool loc [] | continue
    unless p.permitted && p.certificate?.isSome do continue
    let f := o.root.f
    let shifted : FirstPath.Plan src name := {p with
      metadata := p.metadata ++ [f.putWord p.pool.base (f.rowOffset false) (p.pos+1)]}
    let oldRoot : FirstPath.Plan src name := {p with
      metadata := p.metadata ++ [f.putWord p.tail.base (f.rowOffset false) p.tail.file.pos]}
    let labelView := fun (b : ByteArray) => ((FirstPath.labelDirectory b.size).run.run b).toOption
    let some oldNames := labelView oldRoot.output | throw (IO.userError "lost original section names")
    let some newNames := labelView p.output | throw (IO.userError "lost emitted section names")
    let tailFile := fun (b : ByteArray) => do
      let got ← Removal.original? b true
      return (← got.root.sections.find? (·.base == p.tail.base)).file
    unless tailFile oldRoot.output == some p.tail.file && tailFile p.output == some p.tailArea &&
      p.tail.file != p.tailArea && oldNames == newNames && newNames == p.names && !(reread oldRoot) &&
      !oldRoot.certificate?.isSome && (Dynamic.Named.path? oldRoot.output).toOption == some (some name) do
      throw (IO.userError "retaining the old terminal section origin changed an indexed label or the path")
    let alternate : FirstPath.Plan src name := {p with term := p.term+1}
    unless FirstPath.set? src name == some p.output do throw (IO.userError "different public output")
    unless reread p && !shifted.certificate?.isSome && !(reread shifted) &&
      !alternate.certificate?.isSome && reread alternate do
      throw (IO.userError "the fresh readers or controls differed")
    IO.println s!"{file} LOAD {i}, {src.size} source bytes, {p.pos-src.size} padding, {p.appended.size} appended bytes"
    return
  throw (IO.userError "no original LOAD supplied the certificate")

def main (args : List String) : IO Unit := do
  let path :: files := args | throw (IO.userError "expected PATH FILE...")
  unless !files.isEmpty do throw (IO.userError "expected at least one file")
  files.forM (checkFile · path.toUTF8)
