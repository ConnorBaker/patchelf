import FinishSource
open Patchelf Elf ClassView Fields Fields.Columns Patchelf.Research.Growth
def run (src raw : ByteArray) : IO Unit := do
  let v ← IO.ofExcept (view src)
  let b ← IO.ofExcept (mipsPathSource v src false)
  let o ← IO.ofExcept (elect b)
  let refs ← IO.ofExcept (o.v.dynamicStrings b)
  let ⟨h⟩ ← IO.ofExcept (qualify o b raw refs 4096)
  let c := Patchelf.Research.Growth.choose o b raw refs 4096 h
  let r ← IO.ofExcept (finishSource o b raw refs c.plan (extractWords c.plan.operations.writes.toList))
  have _proof := finishedChoice o b raw refs 4096 h c r
  let full ← IO.ofExcept (insertDynamicString b raw 15 false none 4096 false true (mipsPath:=true))
  let publicOut ← IO.ofExcept (setClassPath src raw true none 4096 false)
  let expected ← IO.ofExcept c.plan.emit
  let w ← IO.ofExcept (view full)
  let named ← IO.ofExcept (w.dynamicStrings full)
  let direct ← IO.ofExcept (runtimeStrings w full)
  unless full==expected && publicOut==full && (o.move b raw).file.bytes full==o.pool.file.bytes b++raw.push 0 &&
    named==changed refs (visibleText raw) && direct==named do throw (IO.userError "public or reopened meanings differ")
  if (StringTable.findNullFrom raw 0 0).isSome then
    let pos := (o.move b raw).file.pos+o.pool.file.len
    let changedByte := full.set! (pos+raw.size-1) (raw[raw.size-1]! ^^^ 1)
    let other ← IO.ofExcept (view changedByte)
    unless (← IO.ofExcept (other.dynamicStrings changedByte))==named && (← IO.ofExcept (runtimeStrings other changedByte))==direct do
      throw (IO.userError "invisible suffix changed loader name")
    let .error "counted string payload differs" := requestedCString changedByte pos raw | throw (IO.userError "changed counted suffix passed")
  IO.println (c.plan.advance,raw.size,visibleText raw,full.size,named.map (fun (k,s) => (k,String.fromUTF8? s)))
def main (args : List String) : IO Unit := do
  let [file,mode] := args | throw (IO.userError "original and mode")
  let src ← IO.FS.readBinFile file
  if mode="main" then
    run src "/nonexistent:$ORIGIN/libs".toUTF8
    for tag in ["X","Y"] do run src ("$ORIGIN/libs".toUTF8.push 0++tag.toUTF8)
  else run src "$ORIGIN/libss".toUTF8
