import Entry
import Bits
open Patchelf Elf ClassView CLI

def operandSite (src : ByteArray) : Except String (Nat × Nat) := do
  let _ ← entryByte src
  let v ← view src
  let f := v.format
  let pc := f.field src f.header 0 .entry
  let (ls,_) ← InitialLoadTail.activation v src .linuxMain
  let load := f.read (← v.runtimeBytes (some ls) src (pc+4) 4) 0 4
  let va := pc/4096*4096 + ((load >>> 10) &&& 4095)
  return (va,(← v.runtimeOrigin (some ls) src va 1).pos)

/-- This experiment chooses one byte strictly after the new NUL, within the original
    selected path occurrence's old spelling. These addresses are acquired from the two files. -/
def fitted (src candidate requested : ByteArray) (mask : UInt8) : Except String ByteArray := do
  let (va,origin) ← operandSite src
  let (next,atOut) ← operandSite candidate
  let v ← view src
  let dyn ← v.section src ".dynamic"
  let st ← v.section src ".dynstr"
  let [(_,off)] := (← v.format.rows src dyn.file).toList.filter (fun row => pathTag row.1)
    | throw "expected one source path"
  let some name := (StringTable.mk (st.file.bytes src)).lookup off | throw "missing source spelling"
  let start := st.file.pos + off
  need (va==next && origin==atOut && src.size==candidate.size && start+requested.size < origin &&
    origin < start+name.size && candidate.extract start (start+requested.size+1)==requested.push 0)
    "outside fitted obsolete spelling"
  let some old := src[origin]? | throw "missing original operand"
  let some base := candidate[atOut]? | throw "missing fitted operand"
  return candidate.set! atOut (FittedBits.choose old base mask)

def contexts (mask : UInt8) := [FileConsumer.retain "masked entry operand" fun b => do
    return (← entryByte b).toUInt8 &&& mask]

def meaningAt (b : ByteArray) : Except String String := do
  let some role ← pathNameSource b | throw "missing ELF string roles"
  let v ← view b
  return reprStr (role.meaning.linked,role.meaning.worlds,← runtimeStrings v b)

