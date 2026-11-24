import SourceFile
import Slot

private def probe (src : ByteArray) (report mode a b : String) : IO Unit := do
  let result ← match mode with
    | "resident" =>
      match Resident.certifiedWrites src a b with
      | none => pure "none"
      | some ws =>
        IO.FS.writeBinFile (report ++ ".elf") (Editor.Header.emit src ws.val)
        pure ("some " ++ reprStr (ws.val.map fun (at_, raw) => (at_, raw.data.toList)))
    | "path" =>
      match Fit.qualify src a with
      | .error e => pure ("error " ++ e)
      | .ok out =>
        IO.FS.writeBinFile (report ++ ".elf") out.val
        pure "ok"
    | "lookup" =>
      match Editor.StringPool.lookup src a.toNat! with
      | .error e => pure ("error " ++ e)
      | .ok name => pure (reprStr name.data.toList)
    | _ => throw (IO.userError "unknown operation")
  IO.FS.writeFile report result

initialize runProbe : Unit ← do
  if let some job ← IO.getEnv "PATCHELF_POOL_PROBE" then
    match (← IO.FS.readFile job).splitOn "\n" with
    | [input,report,mode,a,b] => probe (← IO.FS.readBinFile input) report mode a b
    | _ => throw (IO.userError "invalid probe arguments")
