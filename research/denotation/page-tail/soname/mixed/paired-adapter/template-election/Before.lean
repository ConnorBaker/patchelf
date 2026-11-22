import OldBody
open Patchelf.Elf
example (e : ElfFile) (d : Option (DynamicSection ds)) :
    Comparison.previous e d = Adapter.applyDynamic e d := rfl
example (e : ElfFile) (d : ValidElfFile) : Comparison.previousToElfFile e d = Adapter.toElfFile e d := rfl
