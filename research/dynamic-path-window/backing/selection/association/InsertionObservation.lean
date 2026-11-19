import ObservedRemoval
open ElfDenotation Growth DirectBoundary DirectSpecification
def main (args : List String) : IO Unit := do
  let [left, right] := args | throw (IO.userError "SOURCE CANDIDATE")
  let src := Buffer.ofByteArray (← IO.FS.readBinFile left)
  let dst := Buffer.ofByteArray (← IO.FS.readBinFile right)
  let inspect : Except String (List String) := do
    let old ← readBoundary src
    let new ← readBoundary dst
    let paths := fun (im : SharedDocument.Image) =>
      (entriesMeaning im).filter fun e => e.tag == 15 || e.tag == 29
    let other := fun (im : SharedDocument.Image) =>
      (entriesMeaning im).filter fun e => e.tag != 15 && e.tag != 29
    let names := fun (im : SharedDocument.Image) => (paths im).filterMap fun e =>
      e.text.map fun t => (e.tag,t.val.map UInt8.toNat)
    let version := fun (im : SharedDocument.Image) => im.versions.map SharedFormat.Versions.NeedRecord.meaning
    let current := old.image.layout.program
    let first := s!"source rows {old.image.dynamic.rows.length}, program file size {current.fileSize.val}, program memory size {current.memorySize.val}, selected section size {SectionVersions.field old.image.layout.sectionRow .fileSize}"
    let effects := s!"paths {names old.image} -> {names new.image}, ordered remaining entries {other old.image == other new.image}, version needs {version old.image == version new.image}"
    let ox := other old.image
    let nx := other new.image
    let differences := (ox.zip nx).filterMap fun (x,y) =>
      if x != y then some (x.tag,y.tag,x.scalar,y.scalar) else none
    let detail := s!"same nonpath tag sequence {ox.map (·.tag) == nx.map (·.tag)}, lengths {ox.length}/{nx.length}, differing (oldTag,newTag,oldScalar,newScalar) {differences}"
    let oldNames := (List.range old.hash.symbols.length).map (SelectedHash.names old.hash.symbols)
    let newNames := (List.range new.hash.symbols.length).map (SelectedHash.names new.hash.symbols)
    let queries := ([] :: "absent-from-this-fixture".toUTF8.data.toList :: (oldNames++newNames)).eraseDups
    let lookup := fun (b : SelectedHash.Observation) (q : List UInt8) => SelectedHash.gnuQuery b (fun _ _ _ => true) q
    let equal := queries.all fun q => lookup old.hash q == lookup new.hash q
    let found := queries.countP fun q => match lookup old.hash q with
      | some (.ok (_::_)) => true
      | _ => false
    let lookups := s!"selected DYNSYM offsets {old.symbols.offset}/{new.symbols.offset}, equal name sequences {oldNames == newNames}, all-eligible GNU lookup equality {equal} on {queries.length} distinct names ({found} nonempty source results)"
    let pages := [4096,16384,65536].map fun page =>
      let a := GlibcPHTObserver.image page 0 old.image
      let b := GlibcPHTObserver.image page 0 new.image
      let verdict := match ObservedRemoval.projection src old.image page, ObservedRemoval.projection dst new.image page with
        | .ok x,.ok y => s!"equal {x == y}"
        | .error e,_ => "source: "++e
        | _,.error e => "target: "++e
      s!"page {page}, PHT {repr a} / {repr b}, RX {verdict}"
    return first::effects::detail::lookups::pages
  match inspect with
  | .error e => throw (IO.userError e)
  | .ok lines => lines.forM IO.println
