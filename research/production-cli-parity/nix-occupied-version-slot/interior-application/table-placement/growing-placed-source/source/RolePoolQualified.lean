import RolePoolFrame
import LinkedOrigin
open Patchelf.Elf ClassView
namespace FixedOrigin.Version
def PoolOrigin.roles (p : PoolOrigin dst pool) {s : PathNameSource} (seen : pathNameSource dst = .ok (some s)) :
    Except String (PLift (Pools s pool.bytes)) :=
  p.rolePools seen (Normal.linkedOrigin seen)
end FixedOrigin.Version
#print axioms FixedOrigin.Version.PoolOrigin.roles
