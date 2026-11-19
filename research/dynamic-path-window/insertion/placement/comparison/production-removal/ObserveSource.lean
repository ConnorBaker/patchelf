import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.CLI

def main (args : List String) : IO Unit := do
  for name in args do
    let input ← IO.FS.readBinFile name
    let pe ← IO.ofExcept ((parse input).mapError reprStr)
    let e := pe.elf
    let some i := e.dynamicIdx | throw (IO.userError "no selected dynamic section")
    let some sh := (Decode.decodeShdrs input e.header.shoff.val e.header.shnum.toNat)[i]?
      | throw (IO.userError "no selected dynamic declaration")
    let some ph := e.phdrs.find? (·.type == Layout.PhType.PT_DYNAMIC)
      | throw (IO.userError "no selected DYNAMIC segment")
    let some rs := e.dynamic | throw (IO.userError "no parsed DYNAMIC")
    let ps := rs.toList.zipIdx.filter (·.1.isRpathish)
    let rpath ← flagDynStrings e .rpath
    let runpath ← flagDynStrings e .runpath
    let cap := sh.size.val/16
    let runtime := Decode.decodeDynamic input ph.offset.val (ph.filesz.val/16)
    IO.println s!"section {i} at {sh.offset.val} cap {cap}; PT_DYNAMIC at {ph.offset.val} cap {ph.filesz.val/16}"
    IO.println s!"offset agreement {decide e.ptDynamicAgreement}; source section rows {rs.size}, runtime rows {runtime.size}; equal rows {(rs.map fun r => (r.tag.encode,r.value)) == (runtime.map fun r => (r.tag.encode,r.value))}"
    IO.println s!"source path positions {ps.map Prod.snd}; cache absent {(e.findIdxByName ResolutionCache.sectionName.toUTF8).isNone}"
    IO.println s!"flag RPATH {rpath.map String.fromUTF8?}; flag RUNPATH {runpath.map String.fromUTF8?}"

#print axioms main
