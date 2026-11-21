import SuffixPublication
open Patchelf.Elf ClassView NeededReplacement ProviderSource
def showStages (b : ByteArray) : Except String (List (Nat × Nat × Nat × Array (Nat × Nat × Option (Array UInt8)))) := do
  let v ← view b
  let some ls := v.i386Pages b | throw "no i386 roles"
  let os ← v.i386ProgramRoles b ls
  os.mapM fun origin => do
    let (rs,addr,p) ← v.mappedStringTable b ls origin
    let selected := rs.filter fun (r : Nat × Nat) => r.1 == 29 || r.1 == 0x7fffffff
    return (origin,addr,p.size,selected.map fun (r : Nat × Nat) => (r.1,r.2,((StringTable.mk p).lookup r.2).map ByteArray.data))
#eval show IO Unit from do
  for n in ["src","coherent-29.stage","coherent-29.old","coherent-29.actual"] do
    let b ← IO.FS.readBinFile n
    IO.println (n,showStages b)
  let src ← IO.FS.readBinFile "src"
  let old := "libchoice.so".toUTF8
  let name := "VER_2".toUTF8
  let result ← IO.ofExcept (suffixSource src "$ORIGIN/b".toUTF8 old name 1 1 (List.replicate 7 31))
  let expected ← IO.FS.readBinFile "coherent-29.actual"
  unless result.val == expected do throw (IO.userError "published file differs")
  IO.println ("source-qualified output bytes",result.val.size)
