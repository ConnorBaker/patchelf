import PlannedNotes
import NoteAcquire
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.Encoder Patchelf.Elf.Writer VersionSupport
namespace Patchelf.Research.FreshPath
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
def projectedGroups (t : ElfFile) :
    Except String {ns : RoleNotes // roleNotes (encodeBody t) = .ok ns} := do
  let p ← placedHeader t
  CacheWord.acquire p.v (encodedFileSize t) p.seen (encodeBody_size_eq t)
    (tableAt t p) (contentAt t)

def checkGroups (desired : RoleNotes) (t : ElfFile) :
    Except String (PLift (roleNotes (encodeBody t) = .ok desired)) := do
  let ⟨actual,reopened⟩ ← projectedGroups t
  let ⟨eq⟩ ← demand ((actual == desired) = true) "planned mapped NOTE groups differ"
  return ⟨(eq_of_beq eq) ▸ reopened⟩
end Patchelf.Research.FreshPath
#print axioms Patchelf.Research.FreshPath.checkGroups
