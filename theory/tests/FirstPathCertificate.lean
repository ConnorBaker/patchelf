import ElfTheory.FirstPathPublication

/-! From the theory directory, run
`lake env lean --run tests/FirstPathCertificate.lean [--at FILE_OFFSET] PATH FILE...`.
The first source-certified LOAD must match the ordinary setter on each fixture. -/

open ElfTheory Editor

/-- Independently run the complete fresh reader on the chosen bytes. -/
private def reread (p : FirstPath.Plan src name) :=
  (Removal.original? p.output true).any (fun f => decide (p.Matches f))

/-- Replay each premise upstream of the final parser. Moving only the section offset must
    disprove the demanded readings. An alternate stop operand can preserve them. -/
private def checkFile (file : String) (name : ByteArray) (offset : Option Nat) : IO Unit := do
  let src ← IO.FS.readBinFile file
  let some (o,pool) := FirstPath.original? src name | throw (IO.userError "original election failed")
  unless (Addition.setPath? src name false).isNone do throw (IO.userError "earlier path setter won")
  let len := pool.file.len+name.size+1
  for i in [:o.root.programs.size] do
    let candidate := do
      if let some pos := offset then
        let r ← FirstPath.room? o pool [] i
        let bytes := pool.file.bytes src ++ name.push 0
        guard (r.window.pos ≤ pos && pos+bytes.size ≤ min r.window.stop src.size &&
          pos % max pool.alignment 1 == 0 && r.occupied.all (!·.overlaps ⟨pos,bytes.size⟩) &&
          Header.preserves src r.held [(pos,bytes)])
        let loc ← FirstPath.existingAt? src o.root.programs i pos len
        FirstPath.bind? src name o pool loc []
      else
        let pos ← ExtendedLoad.start? src o.root.programs i pool.alignment len
        let loc ← ExtendedLoad.offer? src o.root.programs i pos len
        FirstPath.bind? src name o pool (.extended loc) []
    let some p := candidate | continue
    unless p.permitted && p.certificate?.isSome do continue
    let f := o.root.f
    let shifted : FirstPath.Plan src name := {p with
      metadata := p.metadata ++ [f.putWord p.pool.base (f.rowOffset false) (p.pos+1)]}
    let alternatePos := if p.loc.grows then p.tail.file.pos else p.pos+p.payload.size
    let oldRoot : FirstPath.Plan src name := {p with
      metadata := p.metadata ++ [f.putWord p.tail.base (f.rowOffset false) alternatePos]}
    let labelView := fun (b : ByteArray) => ((FirstPath.labelDirectory b.size).run.run b).toOption
    let some oldNames := labelView oldRoot.output | throw (IO.userError "lost original section names")
    let some newNames := labelView p.output | throw (IO.userError "lost emitted section names")
    let tailFile := fun (b : ByteArray) => do
      let got ← Removal.original? b true
      return (← got.root.sections.find? (·.base == p.tail.base)).file
    unless (tailFile oldRoot.output).map (·.pos) == some alternatePos && tailFile p.output == some p.tailArea &&
      alternatePos != p.tailArea.pos && oldNames == newNames && newNames == p.names && !(reread oldRoot) &&
      !oldRoot.certificate?.isSome && (Dynamic.Named.path? oldRoot.output).toOption == some (some name) do
      throw (IO.userError "moving the terminal section did not isolate the section-order reading")
    let alternate : FirstPath.Plan src name := {p with term := p.term+1}
    unless FirstPath.set? src name == some p.output do throw (IO.userError "different public output")
    unless reread p && !shifted.certificate?.isSome && !(reread shifted) &&
      !alternate.certificate?.isSome && reread alternate do
      throw (IO.userError "the fresh readers or controls differed")
    IO.println s!"{file} LOAD {i}, {src.size} source bytes, pool at {p.pos}, {p.extent-src.size} appended bytes"
    return
  throw (IO.userError "no original LOAD supplied the certificate")

def main (args : List String) : IO Unit := do
  let (offset,args) ← match args with
    | "--at" :: pos :: rest => do
      let some n := pos.toNat? | throw (IO.userError "expected a file offset")
      pure (some n,rest)
    | _ => pure (none,args)
  let path :: files := args | throw (IO.userError "expected [--at FILE_OFFSET] PATH FILE...")
  unless !files.isEmpty do throw (IO.userError "expected at least one file")
  files.forM (checkFile · path.toUTF8 offset)
