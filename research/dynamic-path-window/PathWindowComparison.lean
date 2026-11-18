import PathWindowLaws
import Lean
open ElfDenotation Growth Growth.FormatSpec NameOnly.RuntimeCore
open DirectBoundary JointOperationSpecification

private def oneRX (doc : Boundary b) : Except String Program := do
  let [row] := doc.image.programs.filter (fun x => x.kind.val == 1 && x.flags.val == 5)
    | throw "expect one RX LOAD"
  return row

private def gotOffset (doc : Boundary b) : Except String Nat := do
  let [g] := (doc.image.sections.rows.zip doc.image.sections.names).filter
    (fun r => r.2.val == [46,103,111,116]) | throw "named GOT not unique"
  let off := SectionVersions.field g.1 .offset
  let pos ← mapped (segments doc.image.programs) (SectionVersions.field g.1 .address) 8
  require (pos == off && SectionVersions.field g.1 .fileSize >= 8) "GOT source mapping"
  return off

private def rxBases (doc : Boundary b) (page : Nat) : Except String (Nat × Nat × Nat) := do
  let p ← oneRX doc
  require (page > 0 && p.offset.val%page == p.address.val%page) "page geometry"
  let v := p.address.val / page * page
  let e := (p.address.val+p.fileSize.val+page-1) / page * page
  return (p.offset.val/page*page,v,e-v)

private def projectedOffset (old fresh : Nat × Nat × Nat) (off width : Nat) : Except String Nat := do
  require (old.1 <= off && off+width <= old.1+old.2.2) "outside source RX projection"
  let v := old.2.1+(off-old.1)
  require (fresh.2.1 <= v && v+width <= fresh.2.1+fresh.2.2) "outside target RX projection"
  return fresh.1+(v-fresh.2.1)

private def certifiedSplit (before : Boundary source) (after : Boundary target)
    (got rxGot rxTag : Nat) : Except String
      { _w : Unit // got ≠ rxGot ∨ mapped (segments after.image.programs)
        before.image.layout.program.address.val after.image.layout.program.fileSize.val ≠ .ok rxTag } := do
  let oldRoot := before.image.layout.program.address.val
  let newRoot := after.image.layout.program.address.val
  let order := after.image.order
  if h : (removeChecks before after).all Prod.snd = true then
    have removed : RemoveMeaning before after := by
      simpa [RemoveMeaning,removeChecks,List.all_cons] using h
    if hg : fileWord target order got = .ok newRoot then
      if hr : fileWord target order rxGot = .ok oldRoot then
        if ht : fileTag target order rxTag = .ok 29 then
          return ⟨(),removal_requires_separate_backing before after removed hg hr ht⟩
        else throw "retained RX tag differs"
      else throw "retained RX GOT differs"
    else throw "active GOT differs from selected root"
  else throw "remove meaning failed"

def main (args : List String) : IO Unit := do
  let input::rest := args | throw (IO.userError "source and targets")
  let src := Buffer.ofByteArray (← IO.FS.readBinFile input)
  let .ok before := readBoundary src | throw (IO.userError "source Boundary")
  for path in rest do
    let b := Buffer.ofByteArray (← IO.FS.readBinFile path)
    let .ok after := readBoundary b | throw (IO.userError "target Boundary")
    for page in [4096,16384,65536] do
      let observation : Except String (Nat × Nat × Nat) := do
        let old ← rxBases before page
        let fresh ← rxBases after page
        let oldGot ← gotOffset before
        require ((fileWord src before.image.order oldGot).toOption == some before.image.layout.program.address.val &&
          (fileTag src before.image.order before.image.layout.program.offset.val).toOption == some 29)
          "source does not elect these two values"
        let rxGot ← projectedOffset old fresh oldGot 8
        let rxTag ← projectedOffset old fresh before.image.layout.program.offset.val 16
        let got ← gotOffset after
        let _ ← certifiedSplit before after got rxGot rxTag
        return (got,rxGot,rxTag)
      let result := match observation with
        | .ok (a,g,t) => Lean.toJson [a,g,t]
        | .error e => Lean.toJson e
      IO.println (Lean.Json.mkObj [("page",Lean.toJson page),("result",result)]).compress
