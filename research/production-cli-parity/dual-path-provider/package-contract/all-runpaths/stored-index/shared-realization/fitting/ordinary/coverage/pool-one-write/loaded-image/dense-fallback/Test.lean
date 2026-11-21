import Patchelf.Elf.ClassObjects
import Dense
open Patchelf Elf ClassView
def layer (start len off : Nat) : LoadPages := ⟨⟨start,len⟩,off,⟨0,0⟩,true,true⟩
def split := [layer 0 4096 0,layer 4096 4096 4096]
def single := [layer 0 8192 0]
def v : View := ⟨⟨true,false⟩,3,0,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,#[],#[]⟩
def b : ByteArray := ⟨(Array.replicate 8192 (53 : UInt8)).set! 4096 54⟩
#eval [single,split].map fun ls => (pageOrigin ls ⟨4095,2⟩, (v.runtimeBytes (some ls) b 4095 2).toOption.map (·.data))
#eval [single,split].map fun ls => (pageOrigin ls ⟨8192,0⟩,(v.runtimeBytes (some ls) b 8192 0).isOk)
#eval (v.runtimeBytes none b 8192 0).isOk
#eval (mappedObjectReads split b.size [⟨4095,2⟩] [⟨4095,2⟩]).toOption
def message {α} : Except String α → String
  | .ok _ => "success"
  | .error why => why
#eval [[],[layer 1 1 12288],[layer 0 1 12288]].map fun ls =>
  (message (v.runtimeBytes (some ls) b 0 2), message (LoadedPrototype.bytes v (some ls) b 0 2))
#eval message (v.runtimeBytes none b 8192 0)
#eval (mappedObjectReads [layer 0 4096 0,layer 0 4096 0] b.size [⟨0,1⟩] [⟨0,1⟩]).toOption
