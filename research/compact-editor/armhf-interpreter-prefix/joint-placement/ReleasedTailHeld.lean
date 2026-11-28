import ElfTheory.PairExtent

def main (args : List String) : IO Unit := do
  let [input, path, requested, fixed, output] := args | throw (IO.userError "arguments")
  let src ← IO.FS.readBinFile input
  let some r := ElfPairExtent.choose? src path.toUTF8 requested.toUTF8 [] [⟨fixed.toNat!,1⟩] | throw (IO.userError "refused")
  IO.FS.writeBinFile output r.val
