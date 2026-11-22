import Patchelf.CLI.Flags
open Patchelf Patchelf.CLI

def main (args : List String) : IO Unit := do
  let .files a ← parseFlagArgs args {} false | throw (IO.userError "expected file")
  let f := a.files[0]!
  let opts : Options := {forceRpath := a.has "--force-rpath"
  }
  IO.println s!"soname={a.soleSoname?.isSome} path={a.ordinaryPathSet} fallback={(movablePath? a opts (← IO.FS.readBinFile f)).isSome}"
