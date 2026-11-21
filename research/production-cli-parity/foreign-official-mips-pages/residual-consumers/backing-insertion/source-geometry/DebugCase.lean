import DebugWord
open Patchelf.Elf ClassView
def main (args : List String) : IO Unit := do
  let [srcFile,outFile] := args | throw (IO.userError "source and final-file control")
  let src ← IO.FS.readBinFile srcFile
  let dst ← IO.FS.readBinFile outFile
  let old ← IO.ofExcept (view src)
  let cur ← IO.ofExcept (view dst)
  let dyn ← IO.ofExcept (cur.section dst ".dynamic")
  let rows ← IO.ofExcept (cur.format.rows dst dyn.file)
  let i ← IO.ofExcept (uniqueIndex rows (fun (tag,_) => tag==0x70000035) "debug row")
  let s := cur.format.dynamic.locate .value (dyn.file.pos+i*cur.format.dynamic.size)
  let bad := dst.set! s.pos (dst[s.pos]! ^^^ 1)
  let pass ← IO.ofExcept (repairMipsRldMap old src cur dst)
  let repaired ← IO.ofExcept (repairMipsRldMap old src (← IO.ofExcept (view bad)) bad)
  unless pass==dst && repaired==dst && repaired != bad do throw (IO.userError "debug repair control")
  IO.println (i,s.pos,dst[s.pos]!,bad[s.pos]!,repaired[s.pos]!)
