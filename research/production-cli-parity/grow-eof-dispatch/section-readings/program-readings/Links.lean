import Patchelf.Elf.GrowEOF
import Patchelf.Elf.Parser
open Patchelf.Elf

/-- Report the two role offsets and the three independent program predicates. -/
def main (args : List String) : IO Unit := do
  for arg in args do
    let .ok e := parseImage (← IO.FS.readBinFile arg) | throw (IO.userError "parse refused")
    let some ii := e.interpIdx | throw (IO.userError "no .interp")
    let some di := e.dynamicIdx | throw (IO.userError "no .dynamic")
    let sectionOffset := fun i => (e.sections[i]?.map (·.offset.val))
    let programOffset := fun k => (e.phdrs.find? (·.type == k)).map (·.offset.val)
    IO.println (sectionOffset ii, sectionOffset di, programOffset .PT_INTERP, programOffset .PT_DYNAMIC,
      decide e.ptInterpAgreement, decide e.ptDynamicAgreement, decide e.segmentCongruence,
      decide e.IsLoadable)
