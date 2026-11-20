import Patchelf.CLI.Flags

namespace Patchelf.Research.TinyInterpreter
open Elf CLI

private def program (kind perms : UInt32) (pos size alignment : Nat) : ProgramHeader :=
  { type := ⟨kind⟩, flags := perms, offset := ⟨pos⟩, vaddr := ⟨pos⟩, paddr := ⟨pos⟩,
    filesz := ⟨size⟩, memsz := ⟨size⟩, align := ⟨alignment⟩ }

private def sectionRow (name : UInt32) (flags : UInt64) (addr pos align : Nat)
    (content : SectionContent) : Section :=
  {name, flags, addr := ⟨addr⟩, offset := ⟨pos⟩, link := 0, info := 0,
   addralign := ⟨align⟩, entsize := ⟨0⟩, content}

def original : ElfFile :=
  {header := {ident := {head := ⟨#[127,69,76,70,2,1,1]⟩, osAbi := .systemV,
                         tail := ⟨#[0,0,0,0,0,0,0,0]⟩, head_size := rfl, tail_size := rfl},
              objType := 3, machine := 183, version := 1, entry := ⟨0⟩, phoff := ⟨64⟩,
              shoff := ⟨320⟩, flags := 0, ehsize := 64, phentsize := 56, phnum := 3,
              shentsize := 64, shnum := 3, shstrndx := 2},
   phdrs := #[program 3 4 288 4 1, program 1 5 0 512 16, program 0x600000fb 4 291 1 1],
   sections := #[sectionRow 0 0 0 0 0 (.raw ⟨0⟩ (by decide) ⟨#[]⟩),
     sectionRow 1 2 288 288 1 (.raw ⟨1⟩ (by decide) ("./i".toUTF8.push 0)),
     sectionRow 9 0 0 296 1 (.strtab ⟨"\x00.interp\x00.shstrtab\x00".toUTF8⟩)]}

def parsed : ParsedElf := ⟨original, by decide +kernel⟩

end Patchelf.Research.TinyInterpreter
