import Patchelf.Elf.Parser
import Patchelf.Elf.ClassView
open Patchelf.Elf
open Patchelf.Elf.ClassView
def sample : ByteArray := ⟨#[127,69,76,70,2,1,1,0,0,0,0,0,0,0,0,0,3,0,183,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,0,0,0,0,0,0,0,0,0,0,64,0,56,0,0,0,64,0,4,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,1,0,0,0,0,0,0,28,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,96,1,0,0,0,0,0,0,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,19,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,112,1,0,0,0,0,0,0,32,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,16,0,0,0,0,0,0,0,0,46,115,104,115,116,114,116,97,98,0,46,100,121,110,115,116,114,0,46,100,121,110,97,109,105,99,0,0,0,0,0,0,108,105,98,99,46,115,111,46,54,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
def raw (b : ByteArray) (n : Nat) := (Decode.decodeDynamic b 368 n).map fun x => (x.tag.encodeU64.toNat,x.value.toNat)
#eval match parse sample with | .ok _ => "typed parse: ok" | .error e => s!"typed parse: {repr e}"
#eval (view sample).map fun v => v.dynamicStrings sample
#eval raw sample 2
#eval Format.rows ⟨true,false⟩ sample ⟨368,32⟩
#eval raw (sample.extract 0 384) 1
#eval Format.rows ⟨true,false⟩ (sample.extract 0 384) ⟨368,16⟩
#eval Format.rows ⟨true,false⟩ (sample.extract 0 384) ⟨368,16⟩ false
#eval raw sample 0
#eval Format.rows ⟨true,false⟩ sample ⟨368,0⟩
#eval Reader.readU32 ⟨#[1]⟩ 0
#eval Format.read ⟨true,false⟩ ⟨#[1]⟩ 0 4

def terminal99 := sample.set! 392 99
#eval match parse terminal99 with | .ok _ => "typed parse terminal99: ok" | .error e => s!"typed parse terminal99: {repr e}"
#eval raw terminal99 2
#eval Format.rows ⟨true,false⟩ terminal99 ⟨368,32⟩
def main (args : List String) : IO Unit := do
  let b ← IO.FS.readBinFile args.head!
  IO.println s!"i386 bytes={b.size}"
  IO.println (match parse b with | .ok _ => "typed parse: ok" | .error e => s!"typed parse: {repr e}")
  IO.println (match view b with | .error e => s!"class view: {e}" | .ok v => s!"class view: ok wide={v.format.wide} msb={v.format.msb}; needed={repr (v.printedNeeded b)}")
