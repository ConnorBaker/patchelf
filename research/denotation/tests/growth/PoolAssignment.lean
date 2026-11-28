import ElfTheory.FirstPath

open Editor Editor.Header ElfTheory ElfTheory.NeededRead

private def regs (ws : Writes) := ws.map fun (p,b) => Area.mk p b.size

/-- Source-only operand elections. A first path uses the previous stop literally. -/
private def roleWrites (src : ByteArray) (o : Removal.Original src true) (pool : Area)
    (l : NeededRead.Layout) (index : Nat) (wanted : Option ByteArray) (name : ByteArray) : Option Writes := do
  let g := o.root
  match wanted with
  | none =>
    guard (o.rows.all fun (k,_) => k != 15 && k != 29)
    let endRow := g.named.file.pos+(o.rows.length-1)*(2*g.f.width)
    guard (endRow+4*g.f.width ≤ g.named.file.stop)
    let (0,_) ← (Dynamic.Named.cellAt g.f (g.named.file.bytes src) o.rows.length).toOption | none
    return [g.f.putWord endRow 0 29,g.f.putWord endRow g.f.width index,g.f.putWord endRow (2*g.f.width) 0]
  | some before =>
    let changes ← l.refs.mapM fun r => do
      let old ← r.name src
      if (VersionEdit.change (fun n => if n == before then name else n) r.role old) == old then return []
      guard (r.pool.pos == pool.pos && r.pool.len ≤ pool.len)
      return [(r.word.pos,g.f.encode index r.word.len)]
    let words := changes.flatten
    guard (!words.isEmpty)
    return words

private structure Site where
  pos : Nat
  va : Nat
  memory : Area
  programs : Array Entry
  writes : Writes

private def siteAt (src : ByteArray) (o : Removal.Original src true) (pool : Entry)
    (size idx mode : Nat) (extra dirs : List Area) : Option Site := do
  let g := o.root
  if mode == 0 then
    let p ← g.programs[idx]?
    let t ← readableTail? src g.programs g.sections dirs pool p size true (withinLoad := true)
    if t.writes.isEmpty then return ⟨t.pos,t.va,t.memory,g.programs,[]⟩
    let grows ← ExtendedLoad.offer? src g.programs idx pool.file.stop (size-pool.file.len)
    return ⟨t.pos,t.va,t.memory,grows.programs,grows.writes⟩
  let pos ← FirstPath.position? o pool size idx extra (mode == 2)
  let loc ← ExtendedLoad.offer? src g.programs idx pos size
  return ⟨pos,loc.va,⟨loc.old.va+loc.old.extent,loc.row.extent-loc.old.extent⟩,loc.programs,loc.writes⟩

private def attempt (src : ByteArray) (o : Removal.Original src true) (pool : Entry)
    (l : NeededRead.Layout) (expected : List VersionOwners.Observation) (changes : Writes) (suffix : ByteArray) (extra : List Area) (mode idx : Nat) : Option (Nat × ByteArray) := do
  let g := o.root
  let f := g.f
  let blob := pool.file.bytes src ++ suffix
  let dirs ← [true,false].mapM fun pg => do
    let t ← (tableSpec src pg).toOption
    return Area.mk t.pos (t.count*t.stride)
  let loc ← siteAt src o pool blob.size idx mode extra (Area.mk 0 f.headerSize :: dirs)
  let pos := loc.pos
  guard (pos-src.size ≤ 2*g.pages.foldl max 0 && pos+blob.size < f.limit &&
    decide ((g.named.file :: Area.mk 0 f.headerSize :: dirs).Pairwise fun a b => !a.overlaps b))
  let foreign := g.programs.toList.filterMap fun r => if [1,6].contains r.kind then none else some r.file
  let declared ← g.sections[g.named.info]?
  let (fields,syms) ← (Dynamic.sectionBinding src g.sections declared g.named.info pos loc.va blob.size
    (Area.mk 0 f.headerSize :: dirs ++ foreign)).toOption
  let last ← FirstPath.terminal g.sections pool
  let flags ← (f.read src (last.base+8) f.width).toOption
  let maxPos := max last.file.pos (pos+blob.size)
  guard (flags &&& 2 == 0 && last.va == 0 && last.kind != 0 && last.kind != 8 && last.file.len > 0 &&
    last.file.stop ≤ src.size && maxPos % max 1 last.alignment == 0 && pos % max 1 pool.alignment == 0 &&
    loc.va % max 1 pool.alignment == 0)
  let data := if maxPos == last.file.pos then blob else blob ++ last.file.bytes src
  let a := o.rows.zipIdx.flatMap fun ((k,_),i) =>
    let off := g.named.file.pos+(2*i+1)*f.width
    if k == 5 then [f.putWord off 0 loc.va] else if k == 10 then [f.putWord off 0 blob.size] else []
  let dynamic := a ++ changes
  let header := loc.writes ++ fields ++ [f.putWord last.base (f.rowOffset false) maxPos]
  let packet := ByteArray.mk (Array.replicate (pos-src.size) (0:UInt8)) ++ data
  let ws := header ++ syms ++ [(min src.size pos,packet)] ++ dynamic
  let explicit ← LoadMapping.originalFiles? src g.programs g.pages extra
  let held ← Removal.subscribers? src g o.rows (regs ws)
  let foreignSections := g.sections.toList.filterMap fun s => if s.kind == 8 then none else some s.file
  guard (preserves src (foreignSections ++ foreign) header && preserves src [last.file] syms)
  guard ((held++explicit).all (·.stop ≤ src.size) && preserves src (held++explicit) ws)
  let rowWrites := dynamic.filter fun w => g.named.file.covers ⟨w.1,w.2.size⟩
  let localRows := rowWrites.map fun (p,b) => (p-g.named.file.pos,b)
  let new ← (DynamicRows.scan f (emit (g.named.file.bytes src) localRows)).toOption
  let rowHeld ← Removal.licensesStartup? src g o.rows new (held++explicit)
  guard (preserves src rowHeld rowWrites)
  if (f.read src 16 2).toOption == some 3 && (values o.rows 0x6ffffffb).getLastD 0 &&& 0x08000000 == 0 then
    guard (pageSizes.all (FirstPath.preservesMap g.programs loc.programs))
  let out := emit src ws
  guard ((Area.mk pos blob.size).bytes out == blob)
  guard (ResolutionNote.state out == ResolutionNote.state src && pool.file.bytes out == pool.file.bytes src)
  let m ← VersionOwners.Runtime.route out
  guard (VersionOwners.observeWith (some m) (·.name out) == some expected)
  let memory := loc.memory
  let sites := pool.file :: l.refs.map (·.word) ++ [⟨pos,blob.size⟩] ++ fileReaders g.programs [memory] ++ regs (header++a++syms)
  let x ← TableReplacement.readings sites src l
  let y ← TableReplacement.readings sites out m
  guard (x == y)
  let final ← Removal.original? out true
  let sections := g.sections.map fun s =>
    if s.base == pool.base then {s with file := ⟨pos,blob.size⟩, va := loc.va, extent := blob.size}
    else if s.base == last.base then {s with file := ⟨maxPos,last.file.len⟩} else s
  guard (final.rows == new && final.root.sections == sections && final.root.programs == loc.programs && final.tables == [blob,blob,blob] &&
    final.root.runtime.va == g.runtime.va && final.root.named.file == g.named.file)
  let oldLabels ← ((FirstPath.labelDirectory src.size).run.run src).toOption
  guard (((FirstPath.labelDirectory out.size).run.run out).toOption == some oldLabels)
  guard ((Area.mk maxPos last.file.len).bytes out == last.file.bytes src)
  return (pos,out)

private def solve (src : ByteArray) (path : Option ByteArray) (rename : Option (ByteArray × ByteArray)) (extra : List Area) := do
  let o ← Removal.original? src true
  let g := o.root
  let physical ← g.sections[g.named.info]?
  let l ← VersionOwners.Runtime.route src
  let notes ← (ResolutionNote.inspect src).toOption
  guard (notes.named.isNone && notes.runtime.isEmpty && physical.file == g.strings && g.linked == physical.file && l.pool.pos == physical.file.pos)
  let longest := TableExtent.original l
  let pool := {physical with file := longest, extent := longest.len}
  guard (o.tables.all (fun b => b.data.isPrefixOf (longest.bytes src).data))
  let mut suffix := ByteArray.empty
  let mut writes : Writes := []
  let mut expected ← VersionOwners.observeWith (some l) (·.name src)
  if let some n := path then
    guard (!n.isEmpty && !n.data.contains 0)
    writes := writes ++ (← roleWrites src o pool.file l pool.file.len none n)
    suffix := suffix ++ n.push 0
    expected := (Role.runpath,n) :: expected
  if let some (before,n) := rename then
    guard (!n.isEmpty && !n.data.contains 0)
    writes := writes ++ (← roleWrites src o pool.file l (pool.file.len+suffix.size) (some before) n)
    suffix := suffix ++ n.push 0
    expected := expected.map fun (r,old) => (r,VersionEdit.change (fun x => if x == before then n else x) r old)
  let checkPos := fun tried i => do
    let (p,out) ← attempt src o pool l expected writes suffix extra tried i
    guard (path.isSome || out.size == src.size)
    return (p,out)
  ([0,1,2] : List Nat).findSome? fun b => (List.range g.programs.size).findSome? (checkPos b)

def main (args : List String) : IO Unit := do
  let (file::target::pathFile::wanted::newPath::rest) := args | throw (IO.userError "file target pathfile|- wanted|- renamefile|- [held-va]")
  let src ← IO.FS.readBinFile file
  let path ← if pathFile == "-" then pure none else some <$> IO.FS.readBinFile pathFile
  let rename ← if wanted == "-" then pure none else do pure (some (wanted.toUTF8, ← IO.FS.readBinFile newPath))
  let extras := rest.filterMap fun s => s.toNat?.map (Area.mk · 1)
  let some (p,out) := solve src path rename extras | throw (IO.userError "no original assignment")
  IO.FS.writeBinFile target out
  IO.println (repr (p,out.size))
