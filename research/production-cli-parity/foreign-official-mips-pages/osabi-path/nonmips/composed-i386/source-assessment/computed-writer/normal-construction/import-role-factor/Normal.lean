import Patchelf.Main
def editAndReport (args : List String) : IO UInt32 := do
  for src in args do
    for force in [false,true] do
      let dest := src ++ (if force then ".force" else ".ordinary")
      IO.FS.writeBinFile dest "sentinel".toUTF8
      IO.eprintln s!"{src} {force}"
      IO.println (← _root_.main ((if force then ["--force-rpath"] else []) ++
          ["--set-os-abi","Linux","--set-rpath",".6","--output",dest,src]))
  return 0
#eval editAndReport ["i386","object7","object8","weak","indexed","unused","empty"]
