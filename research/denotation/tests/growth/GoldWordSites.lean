import ElfTheory.FirstPath
open Editor.Header ElfTheory
private def paths (l : NeededRead.Layout) :=
  l.extra.filterMap fun r => if r.role == .rpath || r.role == .runpath then some r.word else none
private def fromLayout (l : NeededRead.Layout) := unionAreas ([⟨l.poolPointerWord,8⟩,⟨l.poolSizeWord,8⟩] ++ paths l)
private def fromRows (base width : Nat) (rows : List (Nat × Nat)) := rows.zipIdx.filterMap fun ((k,_),i) =>
  if [5,10,15,29].contains k then some (Area.mk (base+(2*i+1)*width) width) else none
private def gaps (root : Area) (holes : List Area) :=
  List.zipWith (fun a b => Area.mk a (b-a)) (root.pos :: holes.map Area.stop) (holes.map Area.pos ++ [root.stop])

def main (args : List String) : IO Unit := do
  let source ← IO.FS.readBinFile args.head!
  let some o := Removal.original? source | throw (IO.userError "original lacks dynamic roots")
  let f := o.root.f
  let file := o.root.named.file
  let stride := 2*f.width
  let atTag := fun k => file.pos+stride*o.rows.findIdx (fun r => r.1 == k)
  let origin := file.pos
  let version := atTag 0x6ffffff0
  let stop := atTag 0
  let path := atTag 29
  let row := fun at_ => source.extract at_ (at_+stride)
  let shifted := emit source [(origin,row version),(version,row origin)]
  let endRows := (List.range ((file.stop-stop)/stride)).map (fun i => (stop+i*stride,f.encode 12 f.width))
  for (x,b,count,wrong) in [("original",source,some 552,false),("version first",shifted,some 552,true),
      ("two paths",emit source [(stop,row path)],some 544,true),
      ("path after stop",emit source [(stop+stride,row path)],some 552,false),("no stop",emit source endRows,none,false)] do
    let o := Removal.original? b
    let l := VersionOwners.Runtime.route b
    if let some o := o then
      let file := o.root.named.file
      let f := fromRows file.pos o.root.f.width o.rows
      let cut := fromRows file.pos o.root.f.width (o.rows.filter (·.1 != 0x6ffffff0))
      unless l.map fromLayout == some f && some ((gaps file f).map Area.len).sum == count &&
        (cut != f) == wrong do throw (IO.userError s!"{x}: mismatched routes")
      if let some l := l then
        let (_,objects) ← IO.ofExcept ((PoolUses.queryWith [file] b.size l).run b)
        let current := objects.filter (fun ob => ob.1.pos == o.root.named.va && ob.1.len == file.len)
        unless current.any (fun ob => (ob.2.map Prod.fst) == gaps file f) do throw (IO.userError "original observed directory differs")
        let some retained := Removal.subscribers? b o.root (o.rows.filter (·.1 != 0x6ffffff0)) [file] | throw (IO.userError "original permission missing")
        unless (gaps file f).all retained.contains do throw (IO.userError "wrong filtered-version physical grant")
      IO.println s!"{x}: layout={l.map (fun v => (fromLayout v).map Area.pos)} source={f.map Area.pos} filtered={cut.map Area.pos} bytes={((gaps file f).map Area.len).sum}"
    else unless count.isNone && l.isNone do throw (IO.userError "unexpected failed route")
