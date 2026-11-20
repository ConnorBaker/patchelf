import Patchelf.Elf.RuntimePathStop
import Patchelf.Elf.ClassPathSlot
open Patchelf.Elf Patchelf.Elf.ClassView

def compare (src dst : ByteArray) : Except String Unit := do
  retainRuntimeRelocations src dst
  retainRuntimeRelocations dst src
  let again ← RuntimePathStop.remove dst
  need (again == dst) "repeat removal changed bytes"
  let a ← osPathPayloads src
  let b ← osPathPayloads dst
  need (a == b) "opaque file payload differs"

def main (args : List String) : IO Unit := do
  let a::b::rest := args | return
  IO.ofExcept (compare (← IO.FS.readBinFile a) (← IO.FS.readBinFile b))
  IO.println b
  main rest
