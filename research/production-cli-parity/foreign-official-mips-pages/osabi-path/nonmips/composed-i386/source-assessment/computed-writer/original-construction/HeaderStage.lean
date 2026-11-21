import Patchelf.CLI.Flags
import GeometrySource
open Patchelf Elf ClassView StoredNeeded CLI I386Image
namespace I386Construction
structure Header (input : ByteArray) (code : UInt8) where
  original : View
  staged : ByteArray
  seen : view input=.ok original
  stage : setClassOsAbi original input code=.ok staged
  elf32 : input[4]?=some 1
  little : input[5]?=some 1
  machine : (Format.mk false (input[5]?==some 2)).field input
    (Format.mk false (input[5]?==some 2)).header 0 .machine=3

def header (input : ByteArray) (code : UInt8) : Except String (Header input code) := do
  let ⟨v,seen⟩ ← getRead (view input)
  let ⟨elf,little,machine⟩ ← demand (input[4]?=some 1 ∧ input[5]?=some 1 ∧
    (Format.mk false (input[5]?==some 2)).field input
      (Format.mk false (input[5]?==some 2)).header 0 .machine=3) "original is not little-endian i386"
  if same : (code==input[7]!)=true then
    return ⟨v,input,seen,by simp [setClassOsAbi,same,pure,Except.pure],elf,little,machine⟩
  else
    let cell : Span := ⟨7,1⟩
    let ⟨permission⟩ ← demand ((!v.pht.overlaps cell && !v.sht.overlaps cell && v.exclusive cell)=true)
      "EI_OSABI overlaps another ELF record"
    return ⟨v,input.set! 7 code,seen,by
      simp [setClassOsAbi,same,cell,permission,need,pure,Except.pure,bind,Except.bind],elf,little,machine⟩
end I386Construction
#print axioms I386Construction.header
