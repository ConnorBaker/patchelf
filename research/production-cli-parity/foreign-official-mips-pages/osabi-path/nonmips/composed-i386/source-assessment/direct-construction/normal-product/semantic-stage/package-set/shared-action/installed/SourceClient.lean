import GroupedConstruction
open Patchelf.Elf.ClassView I386Construction

example (p : Published src out text linux force) :
    RoleRequest src out (some (if force then 15 else 29,text.toUTF8)) [] pathStringTag :=
  p.package.roles

#print axioms mainCommand
