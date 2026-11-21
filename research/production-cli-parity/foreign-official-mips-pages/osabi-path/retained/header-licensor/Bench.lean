import SinglePermit
import HeaderPermit
open Patchelf Elf ClassView CLI OsAbiCheck

@[noinline] def checkOld (src : ByteArray) (code : UInt8) : Bool :=
  (OsAbiCheck.resource src code >>= fun c => (permitted c).map (fun _ => ())).isOk
@[noinline] def checkNew (src : ByteArray) (code : UInt8) : Bool :=
  (SinglePermit.resource src code).isOk
def bench (src : ByteArray) (f : ByteArray → UInt8 → Bool) : IO Unit := do
 let start ← IO.monoNanosNow
 let mut count := 0
 for i in [:1000] do
   if f src (if i%2==0 then 0 else 3) then count := count+1
 let stop ← IO.monoNanosNow
 IO.println s!"{count} {(stop-start)/1000000} ms"
#eval show IO Unit from do
 let some s ← IO.getEnv "HEADER_INPUTS" | throw (IO.userError "missing input")
 let src ← IO.FS.readBinFile (s++"/original")
 for f in [checkOld,checkNew,checkNew,checkOld] do bench src f
