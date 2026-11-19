module

public import Patchelf.CLI.FlagArgs
public import Patchelf.CLI.Maps

@[expose] public section

namespace Patchelf.CLI

open Patchelf.Elf

def abiNames : List (UInt8 × String) :=
  [(0,"System V"), (1,"HP-UX"), (2,"NetBSD"), (3,"Linux"), (4,"GNU Hurd"), (6,"Solaris"),
   (7,"AIX"), (8,"IRIX"), (9,"FreeBSD"), (10,"Tru64"), (12,"OpenBSD"), (13,"OpenVMS")]

def flagAbiName (a : OsAbi) : String := Id.run do
  let n := a.encode
  if let some name := abiNames.lookup n then return name
  let digit := fun k => (String.ofList (Nat.toDigits 16 k)).toUpper
  return "0x" ++ digit (n.toNat / 16) ++ digit (n.toNat % 16)

def flagAbi (s : String) : IO OsAbi := do
  let name := s.trimAscii.toString.toLower
  let aliases := [("system-v", 0), ("sysv", 0), ("gnu", 3), ("gnu-hurd", 4), ("hurd", 4)]
  let codes := aliases ++ abiNames.map fun (n, v) => (v.toLower, n)
  let some code := codes.lookup name | throw <| IO.userError "unrecognized OS ABI"
  return OsAbi.ofByte code

/-- Each consecutive action reads the preceding result. No partially updated file is published. -/
abbrev FlagRun := StateT (ByteArray × ParsedElf) IO

def flagStep (r : Except CliError RunResult) : FlagRun Unit := do
  match r with
  | .error e => throw <| IO.userError e.message
  | .ok .silent => pure ()
  | .ok (.print s) => IO.println s
  | .ok (.bytes bs) =>
    let pe ← IO.ofExcept <| (parse bs).mapError fun e => s!"parse failed: {repr e}"
    set (bs, pe)

def flagDyn (opts : Options) (name : String)
    (f : (v : ValidElfFile) → v.dynamic.isSome → ValidElfFile) : FlagRun Unit := do
  flagStep (runDynOp opts name (← get).2.elf f)

def flagNoPre (opts : Options) (f : ValidElfFile → ValidElfFile) : FlagRun Unit := do
  flagStep (runOpNoPre opts (← get).2.elf f)

def flagClearVersion (opts : Options) (sym : String) : FlagRun Unit := do
  let e := (← get).2.elf
  let tv ← IO.ofExcept <| (Adapter.ofElfFile e).mapError reprStr
  if hd : tv.dynsym.isSome then
    if hv : tv.versym.isSome then
      let v := clearSymbolVersion tv sym ⟨hd, hv⟩
      flagStep (.ok (.bytes (encodeWith opts.pageSize (Adapter.toElfFile e v))))
    else throw <| IO.userError "cannot find section '.gnu.version'"
  else throw <| IO.userError "cannot find section '.dynsym'"

def flagLine (bytes : ByteArray) : IO Unit := do
  (← IO.getStdout).write (bytes.push 10)

def flagDynStrings (e : ElfFile) (tag : DynTag) : IO (List ByteArray) := do
  let some rows := e.dynamic | throw <| IO.userError "cannot find section '.dynamic'"
  let some ds := e.dynstr | throw <| IO.userError "cannot find section '.dynstr'"
  (rows.toList.filter (·.tag == tag)).mapM fun row => do
    let some name := ds.lookup row.value.toNat | throw <| IO.userError "string table index out of bounds"
    return name

def flagRunActions (a : FlagArgs) (opts : Options) : FlagRun Unit := do
  let e := (← get).2.elf
  if a.has "--print-interpreter" then
    let some bytes := e.interp.bind Run.readInterpPath
      | throw <| IO.userError "cannot find section '.interp'. The input file is most likely statically linked"
    flagLine bytes
  if a.has "--print-os-abi" then IO.println (flagAbiName e.header.ident.osAbi)
  if let some name := a.value "--set-os-abi" then
    let abi ← flagAbi name
    if abi.encode != e.header.ident.osAbi.encode then
      -- EI_OSABI is a header byte independent of section layout.
      flagStep (.ok (.bytes ((← get).1.set! 7 abi.encode)))
  if e.header.objType == 3 && (a.has "--print-soname" || (a.value "--set-soname").isSome) then
    let soname := (← flagDynStrings e .soname).getLast?
    if a.has "--print-soname" then
      if let some s := soname then
        if !s.isEmpty then flagLine s
    if let some s := a.value "--set-soname" then
      if soname != some s.toUTF8 then flagDyn opts "setSoname" fun v h => modifySoname v .set s h
  if let some path := a.value "--set-interpreter" then
    if !path.isEmpty && (e.interp.bind Run.readInterpPath != some path.toUTF8) then
      if e.interp.isNone then throw <| IO.userError "cannot find section '.interp'"
      flagNoPre opts fun v => setInterpreter v path
  let current := (← get).2.elf
  let pathRequested := a.has "--print-rpath" || a.has "--shrink-rpath" || a.has "--remove-rpath"
    || (a.value "--set-rpath").isSome || (a.value "--add-rpath").isSome
  let runpath ← if pathRequested then (·.getLast?) <$> flagDynStrings current .runpath else pure none
  let rpath ← if pathRequested then (·.getLast?) <$> flagDynStrings current .rpath else pure none
  let oldPath := runpath.orElse fun _ => rpath
  if a.has "--print-rpath" then
    flagLine (oldPath.getD {})
  if a.has "--print-execstack" then
    IO.println ("execstack: " ++ match Run.execstackState current with
      | some true => "X" | some false => "-" | none => "?")
  else if a.has "--clear-execstack" || a.has "--set-execstack" then
    let enable := !a.has "--clear-execstack"
    let present := current.phdrs.findIdx? (·.type == Layout.PhType.PT_GNU_STACK)
    let some i := present.orElse fun _ => current.phdrs.findIdx? (·.type == Layout.PhType.PT_NULL)
      | throw <| IO.userError "adding PT_GNU_STACK requires a spare program header in this writer"
    let some ph := current.phdrs[i]? | throw <| IO.userError "invalid program header index"
    let pos := current.header.phoff.val + i * current.header.phentsize.toNat
    if present.isSome then
      let newFlags := if enable then ph.flags ||| ExecstackFlags.PF_X else ph.flags &&& ~~~ExecstackFlags.PF_X
      if newFlags != ph.flags then
        flagStep (.ok (.bytes (Encoder.splice (← get).1 (pos + 4) (Writer.writeU32 newFlags))))
    else
      let stack : ProgramHeader := ⟨Layout.PhType.PT_GNU_STACK, if enable then 7 else 6,
        ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨1⟩⟩
      flagStep (.ok (.bytes (Encoder.splice (← get).1 pos stack.write)))
  if a.has "--shrink-rpath" then
    flagStep (← shrinkRpathResult opts (← get).1 (← get).2 (a.value "--allowed-rpath-prefixes"))
  else if a.has "--remove-rpath" then
    if oldPath.isSome then flagDyn opts "removeRpath" removeRpath
  else if let some arg := (a.value "--set-rpath").orElse fun _ => a.value "--add-rpath" then
    let old := oldPath.bind String.fromUTF8? |>.getD ""
    let path := if (a.value "--add-rpath").isSome && !old.isEmpty then old ++ ":" ++ arg else arg
    if oldPath != some path.toUTF8 || (if opts.forceRpath then runpath.isSome else rpath.isSome && runpath.isNone) then
      let (input, pe) ← get
      flagDyn opts "setRpath" fun v h => replacePath input pe.elf v opts.forceRpath path h
  if a.has "--print-needed" then
    for lib in ← flagDynStrings (← get).2.elf .needed do flagLine lib
  for lib in a.strings "--remove-needed" do
    flagDyn opts "removeNeeded" fun v h => removeNeeded v lib h
  if !a.replacements.isEmpty then flagStep (replaceMany opts (← get).2.elf a.replacements)
  for lib in (a.strings "--add-needed").reverse do
    flagDyn opts "addNeeded" fun v h => addNeeded v lib h
  for sym in a.strings "--clear-symbol-version" do flagClearVersion opts sym
  if a.has "--no-default-lib" then flagDyn opts "noDefaultLib" noDefaultLib
  if a.has "--add-debug-tag" then flagDyn opts "addDebugTag" addDebugTag
  if a.has "--build-resolution-cache" then
    throw <| IO.userError "the Lean writer does not yet support --build-resolution-cache"
  if a.has "--rename-dynamic-symbols" then flagStep (renameMany opts (← get).2.elf a.renames)

def flagFile (a : FlagArgs) (opts : Options) (path : System.FilePath) : IO Unit := do
  let input ← IO.FS.readBinFile path
  let pe ← IO.ofExcept <| (parse input).mapError fun e => s!"parse failed: {repr e}"
  if pe.elf.header.objType != 2 && pe.elf.header.objType != 3 then
    throw <| IO.userError "wrong ELF type"
  let (_, (out, targetElf)) ← (flagRunActions a opts).run (input, pe)
  if out != input then
    if a.has "--no-clobber-old-sections" && pe.elf.sections.map (·.offset) != targetElf.elf.sections.map (·.offset) then
      throw <| IO.userError "the Lean writer cannot retain relocated sections at their original offsets"
    if let .error e := validateBytes out then throw <| IO.userError s!"validate: {e.message}"
  if out != input || (a.value "--output").isSome then
    let dest := opts.outputPath.getD path
    let newFile := !(← dest.pathExists)
    IO.FS.writeBinFile dest out
    if newFile && !System.Platform.isWindows then
      let chmod ← IO.Process.output { cmd := "chmod", args := #["+x", "--", dest.toString] }
      if chmod.exitCode != 0 then throw <| IO.userError chmod.stderr

def flagHelp := "syntax: patchelf
  [--set-interpreter FILENAME]
  [--page-size SIZE]
  [--print-interpreter]
  [--print-os-abi]		Prints 'EI_OSABI' field of ELF header
  [--set-os-abi ABI]		Sets 'EI_OSABI' field of ELF header to ABI.
  [--print-soname]		Prints 'DT_SONAME' entry of .dynamic section. Prints nothing when DT_SONAME is absent
  [--set-soname SONAME]		Sets 'DT_SONAME' entry to SONAME.
  [--set-rpath RPATH]
  [--add-rpath RPATH]
  [--remove-rpath]
  [--shrink-rpath]
  [--allowed-rpath-prefixes PREFIXES]		With '--shrink-rpath', reject rpath entries not starting with the allowed prefix
  [--print-rpath]
  [--force-rpath]
  [--add-needed LIBRARY]
  [--remove-needed LIBRARY]
  [--replace-needed LIBRARY NEW_LIBRARY]
  [--print-needed]
  [--no-default-lib]
  [--no-sort]		Do not sort program+section headers; useful for debugging patchelf.
  [--clear-symbol-version SYMBOL]
  [--add-debug-tag]
  [--build-resolution-cache]
  [--print-execstack]		Prints whether the object requests an executable stack
  [--clear-execstack]
  [--set-execstack]
  [--rename-dynamic-symbols NAME_MAP_FILE]	Renames dynamic symbols. The map file should contain two symbols (old_name new_name) per line
  [--no-clobber-old-sections]		Do not clobber old section values - only use when the binary expects to find section info at the old location.
  [--output FILE]
  [--debug]
  [--version]
  FILENAME...
"

def flagVersion := "patchelf " ++ (include_str "../../../version").trimAscii.toString

def runFlags (args : List String) : IO UInt32 := do
  try
    if args.isEmpty then IO.eprint flagHelp; return (1 : UInt32)
    match ← parseFlagArgs args {} with
    | .help => IO.eprint flagHelp
    | .version => IO.println flagVersion
    | .files a =>
      let debug := a.has "--debug" || (← IO.getEnv "PATCHELF_DEBUG").isSome
      Patchelf.Log.setEnabled debug
      let opts : Options := {
        debug
        pageSize := (a.value "--page-size").bind String.toNat?
        outputPath := ((a.value "--output").filter (· != "")).map System.FilePath.mk
        forceRpath := a.has "--force-rpath" }
      for path in a.files do
        Patchelf.Log.debug s!"processing {path}"
        flagFile a opts path
    return (0 : UInt32)
  catch e =>
    IO.eprintln s!"patchelf: {e}"
    return (1 : UInt32)

end Patchelf.CLI
