import Patchelf.Elf.Parser
import Patchelf.Elf.Encoder
open Patchelf.Elf
def main (args : List String) : IO Unit := do
  let [source,dest] := args | throw (IO.userError "expected input and output directory")
  let .ok e := parseImage (← IO.FS.readBinFile source) | throw (IO.userError "input parser")
  let some last := lastPtLoadIdx e.phdrs | throw (IO.userError "missing original LOAD")
  let states := [("repack",layoutForEncoding e), ("existing",growEOFWithMainBody none e last),
    ("fresh",growEOFWithFreshPtLoad none e), ("relocated",growEOFWithFreshPtLoadReloc none e),
    ("normal",prepLayoutForEncodeWith none e)]
  for (label,out) in states do
    let bytes := encodeBody out
    IO.FS.writeBinFile (System.FilePath.mk dest / label) bytes
    IO.println (label, out.phdrs.size, decide out.ptInterpAgreement, decide out.ptDynamicAgreement,
      decide out.segmentCongruence, decide out.IsLoadable, bytes.size)
