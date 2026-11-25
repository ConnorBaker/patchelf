import Command
open FirstChoice CallbackSource CallbackPublic Editor.Header

#eval show IO Unit from do
  let some top ← IO.getEnv "FIRST_CHOICE_CASES" | throw <| IO.userError "missing cases"
  for entry in ← (System.FilePath.mk top).readDir do
    let b := entry.path
    let src ← IO.FS.readBinFile (b/"original")
    let path ← IO.FS.readFile (b/"path")
    let g ← (← IO.FS.readFile (b/"gap")).toNat?.elim (throw (IO.userError "gap")) pure
    let alternate := (← (b/"separate").pathExists)
    let explicit ← if ← (b/"page").pathExists then do
      let some pg := Page.ofString? (← IO.FS.readFile (b/"page")) | throw <| IO.userError "page"
      pure pg
    else pure Page.omitted
    let pg := match explicit with | .omitted => none | .given _ size _ => some size
    let force ← (b/"force").pathExists
    let tag := if force then 15 else 29
    let some ⟨a,input⟩ := (Editor.Dynamic.witness (prepare src path.toUTF8 tag)).toOption | throw <| IO.userError "input"
    let mut readouts : Array String := #[]
    for attempt in [some a.head, a.separate.map (· ())] do
      if let some (.ok d) := attempt then
        let fits := d.gaps.filter fun i => (d.offer i).isSome
        readouts := readouts.push s!"{d.gaps.length} {d.range.start} {d.range.stop} {fits}"
      else readouts := readouts.push "-"
    IO.FS.writeFile (b/"gaps") (String.intercalate "\n" readouts.toList)
    let chosen := if alternate then a.separate.map (· ()) else some a.head
    if let some (.ok d) := chosen then
      if let some r := d.offer g then
        if (consequences src path.toUTF8 tag pg r).isSome then
          IO.FS.writeBinFile (b/"unranked") (emit (r.base src) r.writes)
    if let some ⟨out,_⟩ := atGap src "app" path force explicit alternate g then IO.FS.writeBinFile (b/"publication") out
    let pageFailed : Option (PLift (FirstRunpath.realize src path.toUTF8 tag pg = .error "placement does not satisfy requested page size")) := do
      let ⟨r,ch⟩ ← select a alternate g
      let ⟨h⟩ ← FileReading.verified (r.accepts pg = false)
      return ⟨pageRefusal input ch h⟩
    if pageFailed.isSome then IO.FS.writeFile (b/"page-refusal") ""
    if (CallbackPublic.refusal src "app" path force explicit).isSome then IO.FS.writeFile (b/"public-refusal") ""
    if (noGap src "app" path force explicit).isSome then IO.FS.writeFile (b/"refusal") ""
