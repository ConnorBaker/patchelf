import CommonDomain
open Patchelf.Research.WatchedPublication
def main (args : List String) : IO Unit := do
  let [file,mode,text,va,old,live] := args | throw (IO.userError "FILE MODE TEXT VA OLD LIVE")
  let src ← IO.FS.readBinFile file
  let ⟨domain,shapes⟩ ← IO.ofExcept (readCommonSource src (mode == "reclassify") text
    ⟨va.toNat!,4⟩ ⟨old.toUTF8,live.toUTF8⟩)
  have _acquired := Original.common domain 55 shapes
  IO.println domain.2.grow.source.placement.phdrs.size
