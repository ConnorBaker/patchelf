import Patchelf.Main
#eval show IO Unit from do
  let some dir ← IO.getEnv "HEADER_INPUTS" | throw (IO.userError "missing files")
  for file in ["original","section","pht","sht"] do
    let src ← IO.FS.readBinFile (dir++"/"++file)
    for abi in ["sysv","linux"] do
      for force in [false,true] do
        let target := dir++"/out"
        IO.FS.writeBinFile target "sentinel".toUTF8
        let code ← _root_.main ((if force then ["--force-rpath"] else [])++
          ["--output",target,"--set-os-abi",abi,"--set-rpath","/nonexistent",dir++"/"++file])
        let out ← IO.FS.readBinFile target
        if code == 0 then
          IO.FS.writeBinFile (dir++s!"/issued-{file}-{if abi=="sysv" then 0 else 3}-{force}") out
        let diff := (List.range out.size).filter (fun i => out[i]? != src[i]?)
        IO.println s!"{file}/{abi}/{force} code={code} same={src==out} delta={diff.take 3} sentinel={out=="sentinel".toUTF8}"
