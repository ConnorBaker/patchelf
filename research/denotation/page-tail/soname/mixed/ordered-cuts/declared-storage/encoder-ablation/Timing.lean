import Guard
open Patchelf.Elf ClassView Encoder
private def manual (e : ElfFile) (r : Span) :=
  !([⟨0,Layout.ehdrSize⟩, ⟨e.header.phoff.val,e.phdrs.size*Layout.phdrSize⟩,
      ⟨e.header.shoff.val,e.sections.size*Layout.shdrSize⟩] : List Span).any r.overlaps &&
    !e.sections.any (fun t => t.type != Layout.ShType.SHT_NULL && t.type != Layout.ShType.SHT_NOBITS &&
      r.overlaps ⟨t.offset.val,t.encodedSize⟩)

def main (args : List String) : IO Unit := do
  let [file, output] := args | throw (IO.userError "source")
  let src ← IO.FS.readBinFile file
  let .ok pe := parse src | throw (IO.userError "source parse")
  let e := pe.elf
  let some i := e.dynamicIdx | throw (IO.userError "source dynamic")
  let some ds := e.dynamic | throw (IO.userError "source rows")
  let out ← IO.FS.readBinFile output
  let .ok reopened := parse out | throw (IO.userError "output parse")
  let some table := reopened.elf.dynamic | throw (IO.userError "output rows")
  let some slot := reopened.elf.dynamicIdx | throw (IO.userError "output slot")
  let some sh := (Decode.decodeShdrs out reopened.elf.header.shoff.val reopened.elf.header.shnum.toNat)[slot]? |
    throw (IO.userError "output descriptor")
  let all := (Array.range (sh.size.val / 16)).map fun n => Decode.decodeDynEntry out (sh.offset.val + 16*n)
  let ephemeral := reopened.elf.updateSectionContent slot (.dynamic all)
  unless table.size == 10 && all.size == 14 && writeArray DynEntry.write all == out.extract sh.offset.val (sh.offset.val+sh.size.val) &&
      decide reopened.elf.dynamicTerminated && !decide ephemeral.dynamicTerminated do
    throw (IO.userError "post-NULL discriminator")
  for copies in [1,64,512] do
    let layout := e.updateSectionContent i (.dynamic ((Array.replicate copies ds).flatten))
    let emitted := encodingWrites layout (fun n _ bytes => n + bytes.size) 0
    for (name,guard) in [("geometry",manual),("encoder",ExtentReview.clear)] do
      let start ← IO.monoNanosNow
      let mut hits := 0
      for n in [:50] do
        if guard layout ⟨src.size*10000+n,1⟩ then hits := hits+1
      let elapsed := (← IO.monoNanosNow)-start
      IO.println s!"{name} {copies} {emitted} {hits} {elapsed}"
