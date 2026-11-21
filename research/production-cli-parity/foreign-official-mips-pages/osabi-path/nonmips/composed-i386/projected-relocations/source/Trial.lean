import ElectedRecords
import Patchelf.Elf.ClassPathSlot
open Patchelf Elf ClassView DirectRelocations I386Relocations
def summary (bytes : ByteArray) := do
 let (_,roles) ← relocationViews bytes View.i386ProgramRoles (fun f addr t _ =>
   (t.role,addr,t.records.data.toList,(relativeOffsets f t.kind t.records).toList,t.relativeAddends.toList))
 return roles
#eval show IO Unit from do
 let some dir ← IO.getEnv "WIRE_CASE" | throw (IO.userError "missing directory")
 let src ← IO.FS.readBinFile (dir++"/original")
 for force in [false,true] do
  let staged := src.set! 7 3
  let out ← IO.ofExcept (setClassPath staged "$ORIGIN/libs".toUTF8 force none 4096 false)
  IO.FS.writeBinFile (dir++s!"/emitted-{force}") out
  for (n,b) in [("original",src),("header",staged),("out",out),("rel",out.set! 664 (out[664]!+1)),("plt",out.set! 672 (out[672]!+1))] do
   IO.println s!"{force}/{n} sample={repr (summary b)} guard={repr (retainRuntimeRelocations src b)}"
