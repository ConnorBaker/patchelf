import Patchelf.CLI.Flags

open Patchelf Elf ClassView CLI

/-- Registered, nonbranching AArch64 entry. Its ADRP uses the entry page, its
LDRB uses the encoded offset, and UBFX returns bit 3 to the Linux exit syscall. -/
def entryByte (src : ByteArray) : Except String Nat := do
  let v ← view src
  let f := v.format
  need (f.wide && !f.msb && f.field src f.header 0 .machine == 183) "expected AArch64 ELF64"
  let (ls, _) ← InitialLoadTail.activation v src .linuxMain
  let pc := f.field src f.header 0 .entry
  let code ← v.runtimeBytes (some ls) src pc 20
  let load := f.read code 4 4
  need (f.read code 0 4 == 0x90000001 && load &&& 0xffc003ff == 0x39400020 &&
    f.read code 8 4 == 0x53030c00 && f.read code 12 4 == 0xd2800ba8 &&
    f.read code 16 4 == 0xd4000001) "different registered entry program"
  let address := pc/4096*4096 + ((load >>> 10) &&& 0xfff)
  return f.read (← v.runtimeBytes (some ls) src address 1) 0 1

def main (args : List String) : IO UInt32 := do
  let [mode, profile, file, text, dest] := args | throw (IO.userError "mode profile file text dest")
  let consumers : List FileConsumer := match profile with
    | "exit" => [FileConsumer.retain "entry exit" (fun b => do return ((← entryByte b) >>> 3) &&& 1)]
    | "byte" => [FileConsumer.retain "entry operand" entryByte]
    | _ => []
  if mode == "ordinary" then
    return ← runFlags ["--set-rpath", text, "--output", dest, file] false (fun _ => consumers)
  let src ← IO.FS.readBinFile file
  if mode == "read" then
    IO.println (← IO.ofExcept (entryByte src))
    return ← runFlags ["--print-rpath", file]
  let a : FlagArgs := {values := [("--set-rpath", .inr text.toUTF8), ("--output", .inl dest)], files := #[file]}
  let o : Options := {outputPath := some dest, consumers}
  let some raw := movablePath? a o src | throw (IO.userError "not eligible for normal recovery")
  let pe ← ordinaryPathInput a src
  let some answer := movedPublication? a o src pe.elf raw | throw (IO.userError "no later offer")
  commitPrepared a o file src (← IO.ofExcept answer)
  return 0
