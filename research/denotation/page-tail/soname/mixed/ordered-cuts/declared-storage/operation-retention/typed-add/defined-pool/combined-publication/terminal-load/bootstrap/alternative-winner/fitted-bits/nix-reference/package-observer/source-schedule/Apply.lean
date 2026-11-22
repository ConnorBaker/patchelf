import Schedule
import Patchelf.CLI.Flags

open Patchelf Elf ClassView CLI
namespace SourceWindow

def mapped (b : ByteArray) := do
  let v ← view b
  let (layers,_) ← InitialLoadTail.activation v b .glibcOpened
  return (v,layers)

def reading (va : Nat) (mask : UInt8) (b : ByteArray) := do
  let (v,layers) ← mapped b
  let window ← v.runtimeBytes (some layers) b (va-31) 63
  let some byte := window[31]? | throw "short package window"
  return (window.extract 0 31,byte &&& mask,window.extract 32 63)

def proposal (src text key : ByteArray) (va : Nat) (mask : UInt8) : Except String (Option ByteArray) := do
  need (va ≥ 31) "source window extends below zero"
  let (v,layers) ← mapped src
  let origin ← v.runtimeOrigin (some layers) src (va-31) 63
  let pos := origin.pos+31
  if h : pos < src.size then choose src text key ⟨pos,h⟩ mask
  else throw "source operand outside file"

def observers (va : Nat) (mask : UInt8) (key : ByteArray) : List FileConsumer :=
  [FileConsumer.retain "package window" (reading va mask),
   ⟨"absent file hash",fun _ out => need (!FileByte.contains out.data key.data) "published file contains the registered hash"⟩]

def publish (srcFile dest : String) (text key : ByteArray) (va : Nat) (mask : UInt8) : IO Unit := do
  let src ← IO.FS.readBinFile srcFile
  let some bytes ← IO.ofExcept (proposal src text key va mask)
    | throw (IO.userError "no eligible byte for the complete stored template")
  let args : FlagArgs := {values:=[("--set-rpath",.inr text),("--output",.inl dest)],files:=#[srcFile]}
  let opts : Options := {outputPath:=some dest,consumers:=observers va mask key}
  let ready ← IO.ofExcept (pathOrNeededBytes args opts src bytes)
  IO.println s!"proposal={bytes.size} preparedExact={ready.1 == bytes}"
  commitPrepared args opts srcFile src ready

end SourceWindow

