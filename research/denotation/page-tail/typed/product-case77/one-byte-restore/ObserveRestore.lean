import CaseRestore
import CaseVacant
open Patchelf Elf FileTrailer
def main (args : List String) : IO Unit := do
  let [sPath,bPath,mode] := args | throw (IO.userError "ORIGINAL RAW vacant|equal|occupied|owned")
  let src ← IO.FS.readBinFile sPath
  let b ← IO.FS.readBinFile bPath
  let pre ← IO.ofExcept ((parse src).mapError reprStr)
  let pe ← IO.ofExcept ((parse b).mapError reprStr)
  let r : Interval := ⟨2048,2049⟩
  let original := split src pre.elf
  let parts := {original with holes := original.holes.push r}
  let holes := parts.holes.filter (hasData src)
  let own := ownership b pe.elf
  let free := !own.ranges.any fun z => r.start<z.stop && z.start<r.stop
  let v := src.extract r.start r.stop
  let suffix := src.extract parts.body.size src.size
  let fixed := src.copySlice r.start b r.start 1 ++ suffix
  let displaced := b ++ v ++ suffix
  let actual ← IO.ofExcept (restore src pre.elf parts b)
  unless holes.size==1 && holes[0]?.map (·.start) ==some r.start && holes[0]?.map (·.stop)==some r.stop &&
      src.size==2049 && b.size==66488 && suffix.size==625 && own.stop≤b.size do throw (IO.userError "layout mismatch")
  let equal := v==b.extract r.start r.stop
  let fits := mode=="vacant" || mode=="equal"
  unless free==(mode != "owned") && equal==(mode=="equal" || mode=="owned") &&
      (hasData b r)==(mode != "vacant") && (actual==fixed)==fits && (actual==displaced)==(!fits) &&
      actual.extract (actual.size-suffix.size) actual.size==suffix do throw (IO.userError "restoration mismatch")
  IO.println s!"{mode}: free={free} empty={!hasData b r} same={equal} fixed={actual==fixed} displaced={actual==displaced} size={actual.size} suffix={suffix.size}"
