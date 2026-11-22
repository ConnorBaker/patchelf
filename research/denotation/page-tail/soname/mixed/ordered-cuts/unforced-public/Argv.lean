import Boundary
import ParsedAt
open Patchelf Elf CLI
namespace BareRunpath

def argv (word dest : String) := ["--set-rpath",word,"--output",dest,"input.elf"]

theorem parsed (word dest : String) (process : Bool) (literal : dest.startsWith "@" = false) :
    parseFlagArgs (argv word dest) {} process = (do
      let raw ← resolvePathValue word 2 process
      return .files (args raw dest "input.elf")) := by
  have left {α β : Type} (x : α) (k : α → IO β) : (pure x >>= k : IO β) = k x := rfl
  simp [argv,args,parseFlagArgs,parseFlagArgs.go,switches,operands,resolveValue,literal,
    FlagArgs.value,FlagArgs.pathValue,FlagArgs.has,List.lookup,left]

theorem command (word dest : String) (process : Bool) (wi wp : Void IO.RealWorld)
    (resolved : resolvePathValue word 2 process wi = .ok raw wp)
    (literal : dest.startsWith "@" = false) (named : dest ≠ "") :
    runFlags (argv word dest) process wi = (do
      try
        let debug := (← IO.getEnv "PATCHELF_DEBUG").isSome
        Patchelf.Log.setEnabled debug
        for file in #["input.elf"] do
          Patchelf.Log.debug s!"processing {file}"
          flagFile (args raw dest "input.elf") {debug,outputPath:=some ⟨dest⟩} file
        return (0 : UInt32)
      catch e =>
        IO.eprintln s!"patchelf: {e}"
        return (1 : UInt32) : IO UInt32) wp := by
  have ingress : parseFlagArgs (argv word dest) {} process wi = .ok (.files (args raw dest "input.elf")) wp := by
    rw [parsed _ _ _ literal]
    change EST.bind _ _ _ = _
    simp only [EST.bind,resolved]
    rfl
  rw [Research.OutputAction.run_parsed_at _ _ dest wi wp rfl ingress rfl named]
  simp only [show (args raw dest "input.elf").has "--debug" = false from rfl,
    show (args raw dest "input.elf").has "--force-rpath" = false from rfl,
    show (args raw dest "input.elf").value "--page-size" = none from rfl,
    Option.bind_none,Bool.false_or,show (args raw dest "input.elf").files = #["input.elf"] from rfl]

end BareRunpath
