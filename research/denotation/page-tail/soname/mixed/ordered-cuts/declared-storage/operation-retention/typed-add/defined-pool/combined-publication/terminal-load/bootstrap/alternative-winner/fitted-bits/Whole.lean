import ReadSlot
open Patchelf Elf ClassView CLI MappedPathSet
def main (args : List String) : IO UInt32 := do
  let [src,mode,dest] := args | throw (IO.userError "source extra|default output")
  let b ← IO.FS.readBinFile src
  let x := "x".toUTF8
  let a : FlagArgs := {values := [("--set-rpath",.inr x),("--output",.inl dest)], files := #[src]}
  let o : Options := {outputPath:=some dest,consumers:=contexts 8}
  let build : Except String _ := do
    let some s ← pathNameSource b | throw "missing path source"
    let (r,pool) :: _ ← pools b s | throw "missing pool"
    let [(_,off)] := (r.rows.filter fun row => pathTag row.1).toList | throw "expected one path"
    let some old := (StringTable.mk r.pool).lookup off | throw "unreadable original path"
    let (_,pos) ← operandSite b
    let extra := if mode=="extra" then [Span.mk pos 1] else []
    let slot := (← withRead extra b pool off old x).val
    let out ← slot.convert 29
    return (out,slot.stop,slot.span.pos,slot.span.len,slot.reads.map fun v => (v.pos,v.len))
  let (out,stop,start,len,reads) ← IO.ofExcept build
  IO.println s!"oldExtent={(start,len)} stop={stop} sourceReads={repr reads} source={← IO.ofExcept (entryByte b)} new={← IO.ofExcept (entryByte out)} structural={(validateBytes out).isOk}"
  let ready ← IO.ofExcept (pathOrNeededBytes a o b out)
  commitPrepared a o src b ready
  return 0
