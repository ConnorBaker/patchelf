import GrowthEnroll
import GrowthSectionRead
open Patchelf.Elf ClassView
namespace FixedOrigin.Version

def certify (src : ByteArray) (q : Output dst) (s t : PathNameSource) :
    Except String (CacheVersions.Readings src dst s t) :=
  enrollSources src q s t (linked src q s.view t.view)

#print axioms certify
end FixedOrigin.Version
