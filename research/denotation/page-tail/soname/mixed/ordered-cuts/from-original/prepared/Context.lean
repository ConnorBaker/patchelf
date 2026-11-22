import Registered
open Patchelf Elf CLI
theorem unforcedDestination (dest : Option System.FilePath) (src raw : ByteArray) (e : ElfFile) :
    separateOrdinaryPool {outputPath := dest} src e raw false = separateOrdinaryPool {} src e raw false := rfl
