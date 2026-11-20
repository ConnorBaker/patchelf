import Patchelf.Elf.ClassPathSlot
open Patchelf.Elf Patchelf.Elf.ClassView
private def summary (label : String) (src : ByteArray) : IO Unit := do
  match StoredRunpath.read src with
  | .error e => IO.println s!"{label}.read.error={e}"
  | .ok (r,_) =>
    let refs ← IO.ofExcept (refStrings (r.head.pool.file.bytes src) r.rows.toArray)
    IO.println s!"{label}: bytes={src.size} sht={r.head.v.sht.pos} pool={r.head.pool.file.pos}/{r.head.pool.file.len} dynamic={r.head.dyn.file.pos}/{r.head.dyn.file.len} rows={r.rows.length} names={r.names.length}"
    IO.println s!"{label}.paths={repr (refs.filter (fun r => pathTag r.1)).toList}"
def main (args : List String) : IO Unit := do
  let [input,output,text] := args | throw (IO.userError "INPUT PUBLIC_OUTPUT TEXT")
  let src ← IO.FS.readBinFile input
  let dst ← IO.FS.readBinFile output
  let v ← IO.ofExcept (view src)
  let pool ← IO.ofExcept (v.section src ".dynstr")
  IO.println s!"stored={repr ((StringTable.mk (pool.file.bytes src)).findOffsetOf text.toUTF8)}"
  match StoredRunpath.set v src text.toUTF8 with
  | .ok _ => IO.println "storedSet.ok"
  | .error e => IO.println s!"storedSet.error={e}"
  match setClassPath src text.toUTF8 false none 4096 false with
  | .ok out => IO.println s!"classSet.ok bytes={out.size} equalsPublic={out==dst}"
  | .error e => IO.println s!"classSet.error={e}"
  summary "source" src
  summary "target" dst
  match StoredRunpath.read src, StoredRunpath.read dst with
  | .ok (a,_),.ok (b,_) => IO.println s!"namesEqual={a.names==b.names}"
  | _,_ => pure ()
