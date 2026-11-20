/-
  InterpSection — the `.interp` section (typed).

  Stored as a POSIX byte path with the implicit trailing NUL added
  at encode time.  The path is the WHOLE section content; no internal
  structure.  Ops treat it as a single-field overwrite.
-/
module

public import Patchelf.Elf.Basic -- For the Repr ByteArray instance

@[expose] public section

namespace Patchelf.Elf

/-- The ELF interpreter path.  The trailing NUL is implicit (added by
    encode), so callers store just the path bytes. -/
structure InterpSection where
  path : ByteArray
  deriving Repr

namespace InterpSection

/-- Encode to wire bytes: path + trailing NUL. -/
def toBytes (s : InterpSection) : ByteArray := s.path ++ (⟨#[0]⟩ : ByteArray)

/-- The encoded size of an InterpSection is `path.size + 1`. -/
@[simp] theorem toBytes_size (s : InterpSection) :
    s.toBytes.size = s.path.size + 1 := by
  unfold toBytes
  rw [ByteArray.size_append]
  rfl

/-- The pathname passed to the kernel ends at the first NUL, including for
    a counted response-file operand containing an embedded NUL. -/
def visible (path : ByteArray) : ByteArray :=
  (StringTable.findNullFrom path 0 0).getD path

/-- Construct from a Lean String. -/
def ofString (s : String) : InterpSection := ⟨s.toUTF8⟩

end InterpSection
end Patchelf.Elf
