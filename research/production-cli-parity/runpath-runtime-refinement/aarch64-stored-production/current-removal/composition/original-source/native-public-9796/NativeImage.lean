import NativeExtents
namespace Patchelf.Research.NativeExtents
open Patchelf.Elf ClassView StoredNeeded Research.Soname

def originalRows (src : ByteArray) (h : ElfHeader) :=
  Decode.decodeShdrs src h.shoff.val h.shnum.toNat

def fileWith (src : ByteArray) (h : ElfHeader) (sections : Array Elf.Section) : ElfFile :=
  ⟨h, Decode.decodePhdrs src h.phoff.val h.phnum.toNat, sections⟩

def reopened (src : ByteArray) (h : ElfHeader) :=
  fileWith src h (sectionsFromShdrs src (originalRows src h))

end Patchelf.Research.NativeExtents
