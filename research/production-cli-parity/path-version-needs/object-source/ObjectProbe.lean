import ObjectResource
open Patchelf.Elf ClassView StoredNeeded VersionSupport

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "INPUT")
  let src ← IO.FS.readBinFile file
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "absent source")
  let text := "/nix/store/nhrkwapk0zzzmc8x1f2k24qpyz9gy5qb-gcc-16.2.0-lib/lib".toUTF8
  let p ← IO.ofExcept (MappedPathSet.prepare src s 29)
  let some (picked,ws) ← IO.ofExcept (planPathIndices p.format src text p.sites (fun _ => true) p.fixed p.reads)
    | throw (IO.userError "no source plan")
  let cert ← IO.ofExcept (objSource src ws s)
  IO.println s!"original object resources qualified; nominal observations={cert.val.1.length}; worlds={cert.val.2.length}; actual source plan {picked.map Prod.snd}"
