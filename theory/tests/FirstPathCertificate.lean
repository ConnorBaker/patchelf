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
      metadata := p.metadata ++ [f.putWord p.labels.base (f.rowOffset false) p.labels.file.pos]}
    let labelView := fun (b : ByteArray) => ((FirstPath.labelDirectory b.size).run.run b).toOption
    let some (atOld,oldIdx,oldBytes) := labelView oldRoot.output | throw (IO.userError "lost old label table")
    let some (atNew,newIdx,newBytes) := labelView p.output | throw (IO.userError "lost new label table")
    unless atOld == p.labels.file && atNew == p.labelArea && atOld != atNew && oldIdx == newIdx &&
      oldBytes == newBytes && !(reread oldRoot) && !oldRoot.certificate?.isSome &&
      (Dynamic.Named.path? oldRoot.output).toOption == some (some name) do
      throw (IO.userError "retaining the old label origin changed an indexed name or the path")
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
