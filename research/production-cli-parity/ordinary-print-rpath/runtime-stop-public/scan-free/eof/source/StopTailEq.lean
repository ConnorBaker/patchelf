import Patchelf.CLI.Flags
namespace Patchelf.Research.StopTail
open Elf
deriving instance DecidableEq for ElfIdent, ElfHeader, DynEntry, Symbol, StringTable,
  SectionContent, Section, ElfFile, ParsedElf, FileTrailer.Interval, FileTrailer.Ownership, ClassView.Span
end Patchelf.Research.StopTail
