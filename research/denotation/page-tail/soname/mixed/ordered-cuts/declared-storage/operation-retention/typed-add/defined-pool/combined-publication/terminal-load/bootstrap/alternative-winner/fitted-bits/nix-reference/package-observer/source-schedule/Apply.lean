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

def publish (srcFile dest : String) (text key : ByteArray) (va : Nat) (mask : UInt8) : IO Unit := do
  let src ← IO.FS.readBinFile srcFile
  let (v,layers) ← IO.ofExcept (mapped src)
  let origin ← IO.ofExcept (v.runtimeOrigin (some layers) src (va-31) 63)
  let pos := origin.pos+31
  if h : pos < src.size then
    let some proposal ← IO.ofExcept (choose src text key ⟨pos,h⟩ mask)
      | throw (IO.userError "no eligible byte for the complete stored template")
    let args : FlagArgs := {values:=[("--set-rpath",.inr text),("--output",.inl dest)],files:=#[srcFile]}
    let cleared : FileConsumer := ⟨"absent file hash",fun _ out =>
      need (!FileByte.contains out.data key.data) "published file contains the registered hash"⟩
    let opts : Options := {outputPath:=some dest, consumers:=[FileConsumer.retain "package window" (reading va mask),cleared]}
    let ready ← IO.ofExcept (pathOrNeededBytes args opts src proposal)
    IO.println s!"site={pos} proposal={proposal.size} preparedExact={ready.1 == proposal}"
    commitPrepared args opts srcFile src ready
  else throw (IO.userError "source operand outside file")

end SourceWindow

def main (args : List String) : IO Unit := do
  let [src,dest,text,key,va,mask] := args | throw (IO.userError "source destination request hash VA mask")
  SourceWindow.publish src dest text.toUTF8 key.toUTF8 va.toNat! mask.toNat!.toUInt8
