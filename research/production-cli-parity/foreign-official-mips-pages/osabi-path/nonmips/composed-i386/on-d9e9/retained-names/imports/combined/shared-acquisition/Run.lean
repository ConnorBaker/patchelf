import Patchelf.CLI.Flags
open Patchelf.CLI
def main (args : List String) : IO Unit := do
  for src in args do
    for mode in [false,true] do
      let dest := src ++ (if mode then ".forced" else ".ordinary")
      IO.FS.writeBinFile dest "sentinel".toUTF8
      let opts := ["--print-rpath","--set-os-abi","linux","--set-rpath",".6","--output",dest,src]
      IO.eprintln s!"CASE {src} {mode}"
      IO.println s!"CASE {src} {mode}"
      IO.println (← runFlags ((if mode then ["--force-rpath"] else []) ++ opts))
