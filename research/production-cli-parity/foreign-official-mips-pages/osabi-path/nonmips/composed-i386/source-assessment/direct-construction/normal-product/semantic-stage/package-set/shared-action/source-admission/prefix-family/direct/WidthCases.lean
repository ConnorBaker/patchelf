import DirectCertificate
open PrefixFamily
def widthCases : IO Unit := do
  let some file ← IO.getEnv "PREFIX_INPUT" | throw (IO.userError "missing original")
  let src ← IO.FS.readBinFile file
  for (lbl,b) in [("original",src),("jmprel",src.set! (0x544+17*8+7) 0xff),
        ("versym",src.set! (0x544+23*8+7) 0xff)] do
    for (width,tag) in [(1,15),(12,29),(12,15),(2685,29),(2685,15),(2686,29)] do
      let s := match certificateWidth b width tag with | .ok _ => "all spellings certified" | .error why => why
      IO.println s!"{lbl} n={width} tag={tag} {s}"
#eval widthCases
