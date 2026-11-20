import CacheEnrollment
open Patchelf.Elf Patchelf.Elf.ClassView
namespace CacheOriginalCommand
def command (src : ByteArray) (text dest file : String) :=
  withEnrollment src text dest file CacheRoles.crossSource
end CacheOriginalCommand
#print axioms CacheOriginalCommand.command
