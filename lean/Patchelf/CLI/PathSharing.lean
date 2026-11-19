module

public import Patchelf.CLI

public section
namespace Patchelf.CLI

open Patchelf.Elf

/-- Upstream's sharing decision controls whether a short edit also retargets
    the other path tag. Its named DYNSYM and full physical DYNAMIC participate.
    In 2b4b49d, modifyRPath copies the STRTAB header before forAllStringReferences
    compares its address against each version table's linked section header.
    That comparison fails even when the numeric link selects .dynstr.
    Actual version references still constrain permission to scrub source bytes. -/
def upstreamPathShared (input : ByteArray) (e : ElfFile) (pool : StringTable) (stop : Nat) :
    Except CliError Bool := do
  let fail := Run.badPrecondition "path sharing"
  if pool.bytes[stop]? != some 0 then throw (fail "invalid selected string end")
  let some p := e.dynstrIdx.bind (e.sections[·]?) | throw (fail "missing .dynstr")
  if input.extract p.offset.val (p.offset.val + p.encodedSize) != pool.bytes then
    throw (fail "source dynstr does not agree with selected pool")
  let start := occurrenceStart pool.bytes stop
  let hit := fun n => decide (start ≤ n && n ≤ stop)
  let mut refs := 0
  for name in [".dynsym", ".dynamic", ".gnu.version_d", ".gnu.version_r"] do
    let some idx := e.findIdxByName name.toUTF8 | continue
    let sh := Decode.decodeShdr input (e.header.shoff.val + idx * Layout.shdrSize)
    if name.startsWith ".gnu.version_" then
      if sh.link.toNat ≥ e.sections.size then throw (fail s!"invalid {name} section link")
      continue
    if sh.offset.val + sh.size.val > input.size then throw (fail s!"{name} exceeds input")
    let off := sh.offset.val
    if off % 8 != 0 then throw (fail s!"{name} is not naturally aligned")
    if refs > 1 then continue
    if name == ".dynamic" then
      for j in [:sh.size.val / Layout.dynEntrySize] do
        let d := Decode.decodeDynEntry input (off + j * Layout.dynEntrySize)
        if (d.isRpathish || d.tag == .soname || d.tag == .needed) && hit d.value.toNat then
          refs := refs + 1
          if refs > 1 then break
    else
      for j in [:sh.size.val / Layout.symEntrySize] do
        if hit (Reader.readU32 input (off + j * Layout.symEntrySize)).toNat then
          refs := refs + 1
          if refs > 1 then break
  if refs == 0 then throw (fail "selected path has no physical reference")
  return refs > 1

end Patchelf.CLI
