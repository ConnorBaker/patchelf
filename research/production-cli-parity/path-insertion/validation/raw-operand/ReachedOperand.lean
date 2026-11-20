import InsertionOutput
namespace Patchelf.Research.OutputAction
open CLI Elf

def byteRequest (b : ByteArray) (dest : String) : FlagArgs :=
  { values := [("--output", .inl dest), ("--set-rpath", .inr b)], files := #["input.elf"] }

/-- The only process operand needed by this literal grammar is argv[2]. -/
theorem parsed_raw (s dest : String) (ambiguous : s.contains '�' = true)
    (literal : s.startsWith "@" = false) (literalDest : dest.startsWith "@" = false) :
    parseFlagArgs ["--set-rpath",s,"--output",dest,"input.elf"] {} true =
      (do let bytes ← processOperand 2 s
          return .files (byteRequest bytes dest)) := by
  have first {α β : Type} (x : α) (k : α → IO β) : (pure x >>= k : IO β) = k x := rfl
  have last {α : Type} (x : IO α) : (x >>= pure) = x := by
    funext w
    change EST.bind _ _ _ = _
    cases h : x w <;> simp only [EST.bind,h] <;> rfl
  simp [parseFlagArgs,parseFlagArgs.go,switches,operands,resolvePathValue,resolveValue,
    ambiguous,literal,literalDest,FlagArgs.value,FlagArgs.pathValue,FlagArgs.has,List.lookup,byteRequest,first,last]
  rfl

theorem parsed_raw_at (s dest : String) (ambiguous : s.contains '�' = true)
    (literal : s.startsWith "@" = false) (literalDest : dest.startsWith "@" = false)
    (w w' : Void IO.RealWorld) (bytes : ByteArray) (read : processOperand 2 s w = .ok bytes w') :
    parseFlagArgs ["--set-rpath",s,"--output",dest,"input.elf"] {} true w =
      .ok (.files (byteRequest bytes dest)) w' := by
  rw [parsed_raw s dest ambiguous literal literalDest]
  change EST.bind _ _ _ = _
  simp only [EST.bind,read]
  rfl

end Patchelf.Research.OutputAction
