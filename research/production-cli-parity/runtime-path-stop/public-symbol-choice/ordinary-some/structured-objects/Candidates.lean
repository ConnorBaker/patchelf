import Patchelf.CLI.Flags
open Patchelf.Elf ClassView MappedPathSet
def main (args : List String) : IO Unit := do
  let [sp,rp,dir] := args | throw (IO.userError "src raw output-dir")
  let src ← IO.FS.readBinFile sp
  let raw ← IO.FS.readBinFile rp
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing source")
  let v := raw.extract 0 (raw.data.findIdx (· == 0))
  for (label,cand) in [("ordinary",setClassPath src raw false none 4096 false),("stored",stored src s 29 v true (some raw)),("spelling",rawSpelling src s raw false),("moved",moveRawPool src s raw false)] do
    match cand with
    | .error e => IO.println (label ++ " producer " ++ e)
    | .ok target =>
      IO.FS.writeBinFile (dir ++ "/" ++ label) target
      let chk := checkRaw src s raw false target
      let valid := validateBytes target
      IO.println s!"{label} check={match chk with | .ok _ => "ok" | .error e => e} valid={match valid with | .ok _ => "ok" | .error e => e.message}"
