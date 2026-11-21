import Patchelf
open Patchelf.Elf
example (buf : ByteArray) (s : Section) : ByteArray := sectionFoldStep (buf := buf) (s := s)
