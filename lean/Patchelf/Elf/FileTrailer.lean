module

public import Patchelf.Elf.Parser

@[expose] public section

namespace Patchelf.Elf.FileTrailer

/-- End of the ELF's file-backed ranges. Use the source section declarations,
    including any padding in typed sections. Empty and memory-only ranges own
    no file bytes, regardless of their nominal offsets. -/
def declaredEnd (bytes : ByteArray) (elf : ElfFile) : Nat := Id.run do
  let h := elf.header
  let mut stop := h.ehsize.toNat
  if h.phnum != 0 then
    stop := max stop (h.phoff.val + h.phnum.toNat * h.phentsize.toNat)
  if h.shnum != 0 then
    stop := max stop (h.shoff.val + h.shnum.toNat * h.shentsize.toNat)
  for ph in elf.phdrs do
    if ph.type != Layout.PhType.PT_NULL && ph.filesz.val != 0 then
      stop := max stop (ph.offset.val + ph.filesz.val)
  for sh in Decode.decodeShdrs bytes h.shoff.val h.shnum.toNat do
    if sh.type != Layout.ShType.SHT_NULL && sh.type != Layout.ShType.SHT_NOBITS && sh.size.val != 0 then
      stop := max stop (sh.offset.val + sh.size.val)
  return stop

/-- An application can store an opaque payload past all declared ELF ranges.
    Keep its bytes separate across edits, including edits that grow the ELF. -/
def body (bytes : ByteArray) (elf : ElfFile) : ByteArray :=
  let stop := declaredEnd bytes elf
  if stop < bytes.size then bytes.extract 0 stop else bytes

/-- Attach a retained trailer only after every emitted file-backed extent. -/
def restore (source oldBody newBody : ByteArray) : Except String ByteArray := do
  if oldBody.size == source.size then return newBody
  if newBody == oldBody then return source
  let after ← (parse newBody).mapError fun e => s!"parse failed: {repr e}"
  if declaredEnd newBody after.elf > newBody.size then
    throw "emitted ELF extends past its file-backed data"
  return source.copySlice oldBody.size newBody newBody.size (source.size - oldBody.size)

end Patchelf.Elf.FileTrailer
