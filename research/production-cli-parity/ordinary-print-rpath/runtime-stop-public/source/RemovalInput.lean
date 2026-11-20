import Patchelf.CLI.Flags
namespace Patchelf.Research.GeneralRemoval
open Elf CLI

def request (dest : String) : FlagArgs :=
  {flags := ["--remove-rpath"], values := [("--output",.inl dest)]}

def opts (dest : String) : Options := {outputPath := some ⟨dest⟩}
def start (body : ByteArray) (pe : ParsedElf) : FlagFileState :=
  ⟨ProgramEditSource.ofInput body pe, none, none⟩

theorem pb (x : α) (k : α → IO β) : ((pure x : IO α) >>= k) = k x := rfl
theorem selfBytes (b : ByteArray) : (b == b) = true := (BEq.rfl : (b.data == b.data) = true)
theorem ioOk (x : α) : IO.ofExcept (Except.ok x : Except String α) = pure x := rfl
end Patchelf.Research.GeneralRemoval
