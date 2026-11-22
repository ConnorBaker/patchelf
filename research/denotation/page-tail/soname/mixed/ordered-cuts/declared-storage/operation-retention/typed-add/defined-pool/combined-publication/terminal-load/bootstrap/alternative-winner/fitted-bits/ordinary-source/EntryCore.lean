import Patchelf.Elf.InitialLoadTail

open Patchelf Elf ClassView
namespace EntryObservation

/-- Decode the registered five-instruction entry, its exact byte load,
    and the bit selected by the executed UBFX immediate. -/
def sample (b : ByteArray) : Except String (Nat × Nat × Nat) := do
  let v ← view b
  let f := v.format
  need (f.wide && !f.msb && f.field b f.header 0 .machine == 183) "expected AArch64 ELF64"
  let (ls,_) ← InitialLoadTail.activation v b .linuxMain
  let pc := f.field b f.header 0 .entry
  let code ← v.runtimeBytes (some ls) b pc 20
  let load := f.read code 4 4
  let ins := f.read code 8 4
  let bit := (ins >>> 16) &&& 63
  need (f.read code 0 4 == 0x90000001 && load &&& 0xffc003ff == 0x39400020 &&
    bit < 8 && ins == 0x53000000 ||| (bit <<< 16) ||| (bit <<< 10) &&
    f.read code 12 4 == 0xd2800ba8 && f.read code 16 4 == 0xd4000001) "different registered entry"
  let addr := pc/4096*4096 + ((load >>> 10) &&& 4095)
  return (bit,addr,f.read (← v.runtimeBytes (some ls) b addr 1) 0 1)

def exitBit (b : ByteArray) : Except String Nat := do
  let (bit,_,value) ← sample b
  return (value >>> bit) &&& 1

end EntryObservation
