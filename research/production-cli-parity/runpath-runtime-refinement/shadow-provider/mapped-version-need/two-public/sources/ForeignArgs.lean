import ForeignOutput
namespace Patchelf.Research.NeededPublic
open Elf CLI OutputAction

def replacements (x y u v : ByteArray) : List StoredNeeded.Names :=
  (u,v) :: [(x,y)].filter (·.1 != u)
def args (x y u v : ByteArray) (dest : String) : FlagArgs :=
  {replacements := replacements x y u v, values := [("--output",.inl dest)], files := #["input.elf"]}
def options (dest : String) (dbg : Bool) : Options :=
  {debug := dbg, outputPath := some ⟨dest⟩}
def argv (a b c d dest : String) : List String :=
  ["--replace-needed",a,b,"--replace-needed",c,d,"--output",dest,"input.elf"]

theorem parsed (a b c d dest : String) (process : Bool) (literal : dest.startsWith "@" = false) :
    parseFlagArgs (argv a b c d dest) {} process = (do
      let x ← operandBytes a 2 process
      let y ← operandBytes b 3 process
      let u ← operandBytes c 5 process
      let v ← operandBytes d 6 process
      return .files (args x y u v dest)) := by
  have left {α β : Type} (x : α) (k : α → IO β) : (pure x >>= k : IO β) = k x := rfl
  simp [argv,args,replacements,parseFlagArgs,parseFlagArgs.go,switches,operands,resolveValue,literal,
    FlagArgs.value,FlagArgs.pathValue,FlagArgs.has,List.lookup,left]
end Patchelf.Research.NeededPublic
