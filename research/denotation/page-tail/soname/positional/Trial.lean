import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.CLI

def positionalStep (p : Cli.Parsed) : IO UInt32 :=
  runWithBytes p fun opts input pe => do
    let raw := ((p.positionalArg! "soname").as! String).toUTF8
    try
      let names ← flagDynStrings pe.elf .soname
      let st : FlagFileState := ⟨ProgramEditSource.ofInput input pe, none, none⟩
      let (_, out) ← (setWholeSoname opts st raw (names.getLast? == some raw)).run st
      return .ok (.bytes out.bytes)
    catch e => return .error (Run.badPrecondition "setSoname" e.toString)

def trialRoot : Cli.Cmd := .init cmdRoot.meta cmdRoot.run (cmdRoot.subCmds.map fun c =>
  if c.meta.name == "set-soname" then .init c.meta positionalStep c.subCmds c.extension? else c) cmdRoot.extension?

def main (args : List String) : IO UInt32 := trialRoot.validate args
