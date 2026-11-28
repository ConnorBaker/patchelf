import Editor.SectionSymbols
import ElfTheory.DynamicRows
import ElfTheory.LoadMapping

open Editor Editor.Header ElfTheory

/-- Research inverse for adjacent O32 PT_NOTE and PT_DYNAMIC in the archived versioned package. -/
def ordered? (src : ByteArray) (minimum : Nat) (fixedABI : Bool) : Option ByteArray := do
  let ((ph,ps),(sh,ss)) ← (readDirectory src).toOption
  let f := format src
  guard (!f.wide && !f.big && (f.read src 18 2).toOption == some 8)
  let [note] := ps.toList.filter (·.kind == 4) | none
  let [dyn] := ps.toList.filter (·.kind == 2) | none
  let [table] := ss.toList.filter (·.kind == 6) | none
  guard (table.file == dyn.file && table.va == dyn.va && note.file.stop == table.file.pos &&
    note.va+note.file.len == table.va && note.file.len == note.extent && dyn.file.len == dyn.extent)
  let rows ← (DynamicRows.scan f (table.file.bytes src)).toOption
  guard (!rows.any (fun r => r.1 == 21) && note.file.len ≥ 8)
  let dirs := [Area.mk 0 f.headerSize,ph,sh]
  let (load,loc) ← ps.toList.findSome? fun p =>
    (readableTail? src ps ss dirs note p note.file.len false minimum).map (p,·)
  let length := loc.pos+note.file.len-load.file.pos
  let layers := ps.map fun p => if p.base == load.base then
    {p with file := ⟨p.file.pos,length⟩, extent := length} else p
  guard (LoadMapping.agrees ps layers)
  let packets := ss.toList.filter (·.kind == 7)
  guard (packets.Pairwise fun a b => !a.file.overlaps b.file)
  let relocate := fun (e : Entry) (pg : Bool) (p va len : Nat) =>
    [f.putWord e.base (f.rowOffset pg) p,f.putWord e.base (f.rowAddress pg) va,f.putWord e.base (f.rowSize pg) len] ++
      (if pg then [f.putWord e.base (f.rowAddress true+4) va,f.putWord e.base f.memorySize len] else [])
  let pack := note.file.bytes src
  let start := dyn.file.pos-8
  let base := dyn.va-8
  let mut ws := loc.writes ++ relocate note true loc.pos loc.va note.file.len ++
    relocate dyn true start base (dyn.file.len+8) ++ [(loc.pos,pack),(start,f.encode 21 4 ++ f.encode 0 4)]
  let mut frames := []
  let mut count := 0
  for (s,i) in ss.toList.zipIdx do
    if s.kind == 7 || s.kind == 6 then
      let isNote := s.kind == 7
      if isNote then
        guard (note.file.covers s.file && s.va == note.va+(s.file.pos-note.file.pos))
        count := count+s.file.len
      let p := if isNote then loc.pos+(s.file.pos-note.file.pos) else start
      let va := if isNote then loc.va+(s.va-note.va) else base
      let len := if isNote then s.file.len else s.file.len+8
      guard (p % max 1 s.alignment == 0 && va % max 1 s.alignment == 0)
      ws := ws ++ relocate s false p va len ++ (← (Dynamic.sectionSymbolFields src ss s i va len dirs).toOption)
  guard (count == note.file.len)
  for symbols in ss do
    if [2,11].contains symbols.kind then
      let names ← ss[symbols.info]?
      guard ((f.read src (symbols.base+36) 4).toOption == some 16 && symbols.file.len%16 == 0)
      for i in [:symbols.file.len/16] do
        let cell := symbols.file.pos+16*i
        let info ← (f.read src (cell+12) 1).toOption
        let owner ← (f.read src (cell+14) 2).toOption
        if info%16 == 1 && owner != 0 then
          let n ← (f.read src cell 4).toOption
          let name ← (StringPool.lookup (names.file.bytes src) n).toOption
          let addr ← (f.read src (cell+4) 4).toOption
          let size ← (f.read src (cell+8) 4).toOption
          if name == "_DYNAMIC".toUTF8 then
            guard (info == 1 && size == 0 && addr == table.va &&
              (owner == 0xfff1 || (ss[owner]?.map (·.base)) == some table.base))
            ws := ws ++ [f.putWord cell 4 base]
          else if name == "__abi_tag".toUTF8 then
            let sec ← ss[owner]?
            guard (info == 1 && sec.kind == 7 && addr == sec.va && size == sec.file.len)
            ws := ws ++ [f.putWord cell 4 (loc.va+(addr-note.va))]
            if fixedABI then frames := ⟨addr,size⟩ :: frames
          else if size != 0 then
            frames := ⟨addr,size⟩ :: frames
  guard (preserves src (fileReaders ps frames) ws)
  return emit src ws

def main : List String → IO Unit
  | [] => pure ()
  | source :: out :: min :: profile :: rest => do
    let some pos := min.toNat? | throw <| IO.userError "invalid minimum"
    unless ["fixed","lookup"].contains profile do throw <| IO.userError "unknown ABI tag profile"
    if let some data := ordered? (← IO.FS.readBinFile source) pos (profile == "fixed") then
      IO.FS.writeBinFile out data
    main rest
  | _ => throw <| IO.userError "expected source output minimum-file-offset fixed|lookup"
