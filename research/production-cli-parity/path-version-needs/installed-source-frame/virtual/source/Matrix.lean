import Certify
import Patchelf.Elf.MappedPathSet
open Patchelf.Elf Patchelf.Elf.ClassView StoredNeeded VersionSupport
def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "source absent")
    let text := "old".toUTF8
    let p ← IO.ofExcept (MappedPathSet.prepare src s 29)
    let some (_,ws) ← IO.ofExcept (planPathIndices p.format src text p.sites (fun _ => true) p.fixed p.reads)
      | throw (IO.userError "stored suffix absent")
    let _ ← IO.ofExcept (qualify src ws s)
    let base ← IO.ofExcept (PathVersionNeeds.atSource src s)
    let out := emit src ws
    let some t ← IO.ofExcept (pathNameSource out) | throw (IO.userError "emitted absent")
    let after ← IO.ofExcept (PathVersionNeeds.atSource out t)
    let r := s.worlds.head!.2
    let some role := r[0]? | throw (IO.userError "role absent")
    let entries ← IO.ofExcept (MappedRequirements.demandRows s.view src role.layers role.rows role.pool)
    let reads := entries.flatMap (·.reads)
    let some last := reads.getLast? | throw (IO.userError "missing auxiliary")
    let some point ← IO.ofExcept (initialOffset role.layers src.size (last.pos+15)) | throw (IO.userError "missing backed auxiliary byte")
    let clash : Words := [(⟨point,1⟩,ByteArray.mk #[src[point]! ^^^ 1])]
    let same : Words := [(⟨point,1⟩,ByteArray.mk #[src[point]!])]
    let changed := (qualify src clash s).isOk
    let agrees := (qualify src same s).isOk
    IO.println s!"{System.FilePath.fileName file}: independent parents {entries.map (·.address)}; original frame yes; source edit changes file {src != out}; demands equal {base == after}; shared auxByte+15 origin {point}, changed qualified {changed}, equal qualified {agrees}"
    unless src != out && base == after && !changed && agrees do throw (IO.userError "control changed")
