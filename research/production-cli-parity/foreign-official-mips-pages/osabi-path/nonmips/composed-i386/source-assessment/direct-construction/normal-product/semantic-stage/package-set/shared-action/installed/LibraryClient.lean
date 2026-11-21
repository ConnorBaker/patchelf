import Patchelf
open Patchelf.Elf.ClassView

-- No command parser, constructor internals, or separately installed proof package.
example (request : RoleRequest src dst req names enrolled) :
    checkPathStringRoles src dst req names enrolled = .ok () :=
  request.checked

example (elf32 : src[4]? = some 1) (little : src[5]? = some 1)
    (seen : view src = .ok v) (active : (v.i386Pages src).isSome = true)
    (accepted : checkPathStringRoles src dst req names enrolled = .ok ()) :
    RoleRequest src dst req names enrolled :=
  (checkPathStringRoles_iff elf32 little seen active).1 accepted

#print axioms checkPathStringRoles_iff
#print axioms RoleRequest.checked
