import Patchelf.Main
open Patchelf Elf ClassView CLI
#eval show IO Unit from do
  for n in ["inputs/ordinary","inputs/large","different","different-meaning","readonly","shadow","no-anchor","longer-section","longer-program","spare","dormant","watch","nobits"] do
    let b ← IO.FS.readBinFile n
    let dst := "control.out"
    IO.FS.writeBinFile dst "SENTINEL".toUTF8
    let st ← _root_.main ["--add-needed","libfoo.so","--output",dst,n]
    let w ← IO.FS.readBinFile dst
    let direct := (addBeforeDynamic b "libfoo.so".toUTF8 4096).map ByteArray.size
    let perm := do
      let v ← view b
      let d ← v.section b ".dynamic"
      let slot := d.addr+12
      return (v.writablePointer b slot,OrderedAdd.writable v b slot)
    IO.println s!"{n} status={st} size={w.size} untouched={w=="SENTINEL".toUTF8} direct={repr direct} DEBUG={repr perm}"
  for n in ["ordinary","large","watch","nobits"] do
    let src ← IO.FS.readBinFile (if n == "watch" || n == "nobits" then n else "inputs/"++n)
    for tag in [".placed",".compact"] do
      let dst ← IO.FS.readBinFile (n++tag)
      let checks := do
        let old ← view src; let fresh ← view dst
        let d ← old.section src ".dynamic"; let d' ← fresh.section dst ".dynamic"
        let some a := old.i386Pages src | throw "old pages"
        let some b := fresh.i386Pages dst | throw "new pages"
        return ((← fresh.stringRoles dst pathStringTag) == (← old.stringRoles src pathStringTag).map (addedDynamicStrings ["libfoo.so".toUTF8]),
          (← i386Imports src) == (← i386Imports dst), (retainRuntimeRelocations src dst).isOk,
          (← i386PathObjects src) == (← i386PathObjects dst), old.writablePointer src (d.addr+12),
          OrderedAdd.writable fresh dst (d'.addr+20),
          (← old.runtimeBytes (some a) src (d.addr+0xa8) 1).toList,(← fresh.runtimeBytes (some b) dst (d.addr+0xa8) 1).toList)
      IO.println s!"{n}{tag} (names,imports,relocs,objects,W,Wmap,old,new)={repr checks}"
