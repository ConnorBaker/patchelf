import RoleCore
open ElfDenotation.Growth
def check (tag : String) (input : ByteArray) (base size idx : Nat)
    (expected : Except String (List UInt8)) : IO Unit := do
  let file := Buffer.ofByteArray input
  let original := ((cstringAt base size idx).run file).value
  let actual := (ElfDenotation.LocalRoles.RoleCore.readText file base size idx).map Subtype.val
  unless reprStr original == reprStr expected && reprStr actual == reprStr expected do
    throw (IO.userError s!"{tag}: {reprStr original} / {reprStr actual}")
  IO.println s!"{tag}: {reprStr actual}"

def main : IO Unit := do
  let pool : ByteArray := ⟨#[127,97,98,0,99,0]⟩
  check "first-NUL" pool 1 5 0 (.ok [97,98])
  check "interior suffix" pool 1 5 1 (.ok [98])
  check "nonzero empty" pool 1 5 2 (.ok [])
  check "last nonempty" pool 1 5 3 (.ok [99])
  check "last NUL" pool 1 5 4 (.ok [])
  check "index first" pool 100 0 0 (.error "string reference outside DT_STRSZ")
  check "index at end" pool 1 5 5 (.error "string reference outside DT_STRSZ")
  check "full suffix even at NUL" pool 1 6 2 (.error "span exceeds file")
  check "unterminated inside bounds" pool 1 2 0 (.error "unterminated dynamic string")
