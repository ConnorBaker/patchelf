import Applied
open Patchelf Elf ClassView CLI SourceWindow
def returnedCase (argv : List String) : IO Unit := do
  let [file,addr,m,dest] := argv | throw (IO.userError "SOURCE VA MASK DEST")
  let src ← IO.FS.readBinFile file
  let key := "sdfjjsa4m5m5pddbg7qqd7zymszfpnm3".toUTF8
  let text := "$ORIGIN/new".toUTF8
  let q ← IO.ofExcept (deliveredOriginal src text key addr.toNat! m.toNat!.toUInt8)
  let ds ← IO.ofExcept (InitialLoadTail.fromImage src)
  let o : Options := {outputPath := some dest,consumers:=observers addr.toNat! m.toNat!.toUInt8 key}
  let pair ← IO.ofExcept (pathOrNeededBytes (args text dest file) o src q.val)
  let spans := ds.map fun group => group.2.map fun read => (read.1.pos,read.1.len)
  IO.println s!"tail={repr spans} file={pair.1 == q.val} warning={pair.2 == some q.val}"
  IO.FS.writeBinFile dest pair.1
#eval show IO Unit from do
  if let some input ← IO.getEnv "PATCH_RETURNED_INPUT" then
    returnedCase [input,(← IO.getEnv "PATCH_RETURNED_VA").get!, (← IO.getEnv "PATCH_RETURNED_MASK").get!,
      (← IO.getEnv "PATCH_RETURNED_OUT").get!]
