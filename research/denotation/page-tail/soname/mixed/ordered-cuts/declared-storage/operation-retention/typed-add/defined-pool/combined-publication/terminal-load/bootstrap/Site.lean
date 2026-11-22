import FinalClosure
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
namespace EnrolledBootstrap
/-- The linked Nix glibc sequence computes image-relative VA 0x3fe18.
The section table and the file position of DYNAMIC do not supply this cursor. -/
theorem nixSite (head : view bytes = .ok v) (wide : v.format.wide = true)
    (little : v.format.msb = false) (machine : Reader.readU16 bytes 18 = 183)
    (load : InitialLoadTail.activation v bytes .linuxMain = .ok (ls, ph))
    (ep : v.format.field bytes v.format.header 0 .entry = 0x20980)
    (readCode : v.runtimeBytes (some ls) bytes 0x1c2d0 0x4750 = .ok code)
    (page : Reader.readU32 code 4 = 0xf0000104) (add : Reader.readU32 code 8 = 0x91386081)
    (table : v.activeRuntimeRows bytes 0x3fe18 416 (some ls) = .ok rows) :
    bootstrapReading ⟨(0x1c2d0,0x4750),0x1c2d4,416⟩ bytes = .ok ((0x20980,code),rows) := by
  simp [bootstrapReading,head,wide,little,machine,load,ep,readCode,page,add,table,need,
    bind,Except.bind,pure,Except.pure]
end EnrolledBootstrap
#print axioms EnrolledBootstrap.nixSite
