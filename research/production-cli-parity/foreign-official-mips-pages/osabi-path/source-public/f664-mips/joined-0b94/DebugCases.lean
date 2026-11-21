import Patchelf.Main
private def debugCases : IO Unit := do
  let some root ← IO.getEnv "MIPS_DEBUG_CASES" | throw (IO.userError "missing root")
  for name in ["free.so","full-relative.so","neighbor.so","owned-padding.so","owned-size.so"] do
    let source := root++"/debug-inputs/"++name
    let dest := root++"/debug-outputs/"++name
    IO.FS.writeBinFile dest "SENTINEL".toUTF8
    IO.println s!"CASE {name} BEGIN"
    let rc ← _root_.main ["--add-debug-tag","--output",dest,source]
    IO.println s!"CASE {name} END {rc}"
#eval debugCases
