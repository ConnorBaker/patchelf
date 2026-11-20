import Patchelf.CLI.Flags
namespace Patchelf.Research.NeededPublic.CacheProjection
open Elf Elf.Layout

def reindex (i current : Nat) := if current = i then 0 else if i < current then current - 1 else current

def rebind (i size : Nat) (s : Symbol) : Symbol :=
  let old := s.st_shndx.toNat
  if old = 0 ∨ old ≥ 65280 ∨ old ≥ size then s else
    {s with
      st_shndx := (reindex i old).toUInt16
      st_value := if old = i ∧ s.st_info &&& 15 = 3 then 0 else s.st_value}

def rebindSection (i count : Nat) (s : Section) : Section :=
  let content := match s.content with
    | .dynsym syms => .dynsym (syms.map (rebind i count))
    | .raw ty h bytes => .raw ty h (if ty = ShType.SHT_SYMTAB then
        writeArray Symbol.write ((Decode.decodeDynsym bytes 0 (bytes.size / 24)).map (rebind i count)) else bytes)
    | c => c
  {s with
    content
    link := (reindex i s.link.toNat).toUInt32
    info := if s.type.raw = 4 ∨ s.type.raw = 9 then (reindex i s.info.toNat).toUInt32 else s.info}

/-- The source determines everything reindexed in the parsed model. -/
def project (e : ElfFile) (i : Nat) (note : Section) : ElfFile := Id.run do
  let kept := e.phdrs.filter fun p => !((p.type == PhType.PT_LOAD || p.type == PhType.PT_NOTE) &&
    p.offset == note.offset && p.filesz.val == note.encodedSize)
  let phdrs := kept.map fun p => if p.type == PhType.PT_PHDR then
    {p with filesz := ⟨kept.size*56⟩, memsz := ⟨kept.size*56⟩, paddr := ⟨p.vaddr.val⟩} else p
  let sections := (e.sections.eraseIdxIfInBounds i).map (rebindSection i e.sections.size)
  let header := {e.header with
    phnum := kept.size.toUInt16
    shnum := sections.size.toUInt16
    shstrndx := (reindex i e.header.shstrndx.toNat).toUInt16}
  return {header,phdrs,sections}

end Patchelf.Research.NeededPublic.CacheProjection
