import Editor.Dynamic

open Editor Header Dynamic

/-- Original-file comparison for the GNU O32 executable in debug-rows.py. -/
def tailDebug (src : ByteArray) : Except String ByteArray := do
  let f := format src
  let (site,(pa,ps)) ← prefixSite src
  let (sa,ss) := site.table
  let d := site.entry
  let rows := (← wordsIn f (d.file.bytes src)).dropLast
  require (!f.wide && (← f.read src 18 2) == 8 && rows.any (·.1 == 0x70000035) &&
    !rows.any (·.1 == 21)) "expected missing DEBUG on a relative O32 source"
  let some support := memorySupport src ps ss (some d) | throw "original linkage"
  let held := fileReaders ps support.ranges
  let some load := ps.find? (fun p => p.kind == 1 && p.info == 5 && p.file.covers d.file)
    | throw "original RX LOAD"
  let some ph := ps.find? (·.kind == 2) | throw "original PT_DYNAMIC"
  let stride := 2*f.width
  let size := d.file.len+stride
  let some t := readableTail? src ps ss [⟨0,f.headerSize⟩,pa,sa] d load size false 0 true
    | throw "no equally permitted file-backed tail"
  let rebase : WordRow × Nat → WordRow := fun ((tag,val),i) =>
    (tag, if tag == 0x70000035 then
      (d.va+i*stride+val+f.limit-(t.va+(i+1)*stride)) % f.limit else val)
  let payload := prefixBytes f ((21,0)::rows.zipIdx.map rebase)
    ((d.file.bytes src).extract (rows.length*stride) d.file.len)
  let index := ss.findIdx (·.base == d.base)
  let (sf,syms) ← sectionBinding src ss d index t.pos t.va size held
  -- The fixture also has one zero-sized local OBJECT referring to the root.
  let mut roots := []
  for tab in ss do
    if tab.kind != 2 && tab.kind != 11 then continue
    let some str := ss[tab.info]? | throw "missing symbol strings"
    for i in [:tab.file.len/16] do
      let recPos := tab.file.pos+i*16
      let info ← f.read src (recPos+12) 1
      if (← f.read src (recPos+14) 2) != index || info%16 == 3 then continue
      require (tab.kind == 2 && info == 1 && (← f.read src (recPos+4) 4) == d.va &&
        (← f.read src (recPos+8) 4) == 0 &&
        (← StringPool.lookup (str.file.bytes src) (← f.read src recPos 4)) == "_DYNAMIC".toUTF8)
        "additional symbol belongs to the moved section"
      roots := f.putWord recPos 4 t.va :: roots
  require (roots.length == 1) "expected one named local _DYNAMIC root"
  let write := f.putWord ph.base
  let fields := [write (f.rowOffset true) t.pos, write (f.rowAddress true) t.va,
    write f.physical t.va, write (f.rowSize true) size, write f.memorySize size]
  let plan := t.writes ++ fields ++ sf ++ syms ++ roots ++ [(t.pos,payload)]
  require (preserves src held plan) "original subscriber changes"
  return emit src plan

def main (args : List String) : IO Unit := do
  let [inp,out] := args | throw <| IO.userError "expected input and output"
  match tailDebug (← IO.FS.readBinFile inp) with
  | .ok result => IO.FS.writeBinFile out result
  | .error e => throw <| IO.userError e
