import AdmitScrub
open Patchelf Elf ClassView DirectRelocations Patchelf.Research.Growth
private def attached (x : Except String α) : Except String {z // x=.ok z} :=
  match x with | .ok z => .ok ⟨z,rfl⟩ | .error e => .error e
private def run (src : ByteArray) (label : String) : IO Unit := do
  let v ← IO.ofExcept (view src)
  let (_,rows) ← IO.ofExcept (v.readDynamicExtent src none (v.dynamicExtents src v.pht.pos) "ambiguous runtime DYNAMIC")
  let ⟨license⟩ ← IO.ofExcept (admitScrub v src rows)
  let ⟨clean,performed⟩ ← IO.ofExcept (attached (mipsPathSource v src false))
  have _transport : v.observeRelocationRows src none rows sample=v.observeRelocationRows clean none rows sample := by
    obtain ⟨b,ok,same⟩ := license
    rw [performed] at ok; cases ok; exact same
  let (area,spans) ← IO.ofExcept (preflight v src)
  let changed := (List.range area.len).filter fun k => src[area.pos+k]? != clean[area.pos+k]?
  unless !changed.isEmpty do throw (IO.userError "scrub unexpectedly stationary")
  let enrolled := supports v src rows
  let [q] := enrolled | throw (IO.userError "expected one REL table")
  let collision : Span := ⟨q.pos,1⟩
  if untouched collision [] q.pos then throw (IO.userError "unprotected selected byte licensed")
  unless untouched collision [collision] q.pos do throw (IO.userError "protected selected byte refused")
  let corrupt := clean.set! q.pos (clean[q.pos]! ^^^ 1)
  if (v.observeRelocationRows src none rows sample).toOption == (v.observeRelocationRows corrupt none rows sample).toOption then
    throw (IO.userError "selected byte mutation insensitive")
  IO.println (label,area.pos,area.len,spans.length,changed.length,q.pos,q.len)
def main (args : List String) : IO Unit := do
  let [original] := args | throw (IO.userError "libfoo original")
  let orig ← IO.FS.readBinFile original
  let prepared ← IO.ofExcept (setClassPath orig "/nonexistent".toUTF8 true none 4096 false)
  run prepared "provider/free"
  let v ← IO.ofExcept (view prepared)
  let pool ← IO.ofExcept (v.section prepared ".dynstr")
  let some load := v.segments.find? (fun p => p.kind==1 && pool.file.pos≥p.file.pos && pool.file.pos+pool.file.len≤p.file.pos+p.file.len) | throw (IO.userError "pool owner")
  let cut := load.file.pos+load.file.len
  run (prepared.set! cut 1) "provider/occupied"
