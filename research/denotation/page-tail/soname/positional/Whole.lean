import Patchelf.CLI.Flags
open Cli Patchelf Patchelf.Elf Patchelf.CLI
def runWhole (p : Parsed)
    (dispatch : Options → ByteArray → ParsedElf → IO (Except CliError RunResult)) :
    IO UInt32 := do
  match optionsOf p with
  | .error ce => IO.eprintln ce.message; return ce.exitCode
  | .ok opts =>
    Patchelf.Log.setEnabled opts.debug
    Patchelf.Log.debug s!"opts = {repr opts}"
    let file := fileOf p
    Patchelf.Log.debug s!"reading {file}"
    let bsOpt ← (IO.FS.readBinFile file : IO ByteArray).toBaseIO
    match bsOpt with
    | .error e =>
        IO.eprintln s!"I/O error reading {file}: {e}"; return 4
    | .ok bs =>
      Patchelf.Log.debug s!"read {bs.size} bytes; parsing"
      match parse bs with
      | .error err =>
          IO.eprintln (parseErrorMessage err); return 2
      | .ok pe =>
        if let .error why := commandSectionNames pe.elf then IO.eprintln why; return 2
        Patchelf.Log.debug s!"parsed: phnum={pe.elf.header.phnum} \
          shnum={pe.elf.header.shnum} \
          dynstr={pe.elf.dynstr.map (·.bytes.size) |>.getD 0}B"
        let parts := Elf.FileTrailer.split bs pe.elf
        match (← dispatch opts bs pe) with
        | .error ce =>
            IO.eprintln ce.message; return ce.exitCode
        | .ok r =>
          (match r with
           | .print _ => Patchelf.Log.debug "result: print"
           | .silent  => Patchelf.Log.debug "result: silent"
           | .bytes b | .cacheEdited b _ => Patchelf.Log.debug s!"result: bytes ({b.size} bytes)")
          match r with
          | .bytes encoded | .cacheEdited encoded _ =>
            match (do
              if encoded == bs then return bs
              let out ← (parse encoded).mapError parseErrorMessage
              Elf.FileTrailer.restore bs pe.elf parts (Elf.FileTrailer.split encoded out.elf).body) with
            | .ok out => runResultToIO opts file bs <| match r with
                | .cacheEdited _ expected => .cacheEdited out expected
                | _ => .bytes out
            | .error err => IO.eprintln err; return 5
          | _ => runResultToIO opts file bs r

def positionalStep (p : Cli.Parsed) : IO UInt32 :=
  runWhole p fun opts input pe => do
    let raw := ((p.positionalArg! "soname").as! String).toUTF8
    try
      let names ← flagDynStrings pe.elf .soname
      let st : FlagFileState := ⟨ProgramEditSource.ofInput input pe, none, none⟩
      let (_, out) ← (setWholeSoname opts st raw (names.getLast? == some raw)).run st
      return .ok (.bytes out.bytes)
    catch e => return .error (Run.badPrecondition "setSoname" e.toString)

def positionalAbi (p : Cli.Parsed) : IO UInt32 :=
  runWithBytes p fun _ input _ => pure do
    let abi ← parseOsAbi ((p.positionalArg! "abi").as! String)
    return .bytes (input.set! 7 abi.encode)

def trialRoot : Cli.Cmd := .init cmdRoot.meta cmdRoot.run (cmdRoot.subCmds.map fun c =>
  if c.meta.name == "set-soname" then .init c.meta positionalStep c.subCmds c.extension? else if c.meta.name == "set-os-abi" then .init c.meta positionalAbi c.subCmds c.extension? else c) cmdRoot.extension?

def main (args : List String) : IO UInt32 := trialRoot.validate args
