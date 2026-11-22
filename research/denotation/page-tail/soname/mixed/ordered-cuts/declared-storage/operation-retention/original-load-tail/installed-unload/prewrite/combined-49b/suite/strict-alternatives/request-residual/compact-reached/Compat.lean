import Patchelf.CLI.Flags
open Patchelf Patchelf.CLI Patchelf.Elf
example (src : ByteArray) (pe : ParsedElf) (retained : Option OldSections.History) : FlagFileState :=
  ⟨ProgramEditSource.ofInput src pe, retained, none⟩
example (src : ByteArray) (s : ClassView.PathNameSource) (raw : ByteArray) (force : Bool) :
    ByteArray → Except String ByteArray := PathOccurrences.check src s raw force
example (a : FlagArgs) (opts : Options) : FlagRun Unit := flagRunActions a opts
