module

public import Patchelf.CLI.FlagArgs
public import Patchelf.CLI.Maps
public import Patchelf.CLI.OldSections
public import Patchelf.Elf.ResolutionCacheIO
public import Patchelf.CLI.PathRows
public import Patchelf.Elf.ClassDynamicFlags
public import Patchelf.Elf.ClassInterpRepair
public import Patchelf.Elf.ClassPathSlot
public import Patchelf.Elf.ClassNeeded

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
structure FlagFileState where
  bytes : ByteArray
  parsed : ParsedElf
  retained : Option OldSections.History
  /-- Original program occurrences, transported through cache header edits. -/
  poolReads : Array PathProgramRead := #[]

abbrev FlagRun := StateT FlagFileState IO

/-- A NEEDED or symbol operation can displace the same pool as a path operation. -/
def poolView (e : ElfFile) : Option (Nat × Nat × ByteArray) := do
  let pool ← e.dynstrIdx.bind (e.sections[·]?)
  let .strtab ds := pool.content | none
  return (pool.offset.val, pool.addr.val, ds.bytes)

def flagStep (r : Except CliError RunResult) (edit : OldSections.Edit := .other) : FlagRun Unit := do
  match r with
  | .error e => throw <| IO.userError e.message
  | .ok .silent => pure ()
  | .ok (.print s) => IO.println s
  | .ok (.bytes bs) =>
    let prev ← get
    if bs == prev.bytes then return
    let parseResult := fun bytes => IO.ofExcept <| (parse bytes).mapError fun e => s!"parse failed: {repr e}"
    let candidate ← parseResult bs
    let requireUsable := edit == .path || poolView prev.parsed.elf != poolView candidate.elf
    let restored ← IO.ofExcept <| restorePathProgramReadsIn prev.poolReads candidate.elf bs requireUsable
    let pe ← if restored == bs then pure candidate else parseResult restored
    let bs := restored
    if let some history := prev.retained then
      let (restored, next) ← IO.ofExcept <|
        (OldSections.retain history edit prev.bytes bs prev.parsed.elf pe.elf).mapError CliError.message
      let parsed ← IO.ofExcept <| (parse restored).mapError fun e => s!"parse failed: {repr e}"
      set { prev with bytes := restored, parsed, retained := some next }
    else set { prev with bytes := bs, parsed := pe }

/-- A pre-existing PT_INTERP may span other sections before .interp. Bind the
updated runtime segment to the same section used by the interpreter action. -/
def flagInterpreter (opts : Options) (path : String) : FlagRun Unit := do
  let e := (← get).parsed.elf
  let tv ← IO.ofExcept <| (Adapter.ofElfFile e).mapError reprStr
  let target := Adapter.applyInterp e (setInterpreter tv path).interp
  let phdrs := updatePhdrsAfterMove target.phdrs none 0 0 target.interpIdx none target.sections
  flagStep (.ok (.bytes (encodeWith opts.pageSize {target with phdrs})))

def flagLine (bytes : ByteArray) : IO Unit := do
  (← IO.getStdout).write (bytes.push 10)

def flagDynStrings (e : ElfFile) (tag : DynTag) : IO (List ByteArray) := do
  let some rows := e.dynamic | throw <| IO.userError "cannot find section '.dynamic'"
  let some ds := e.dynstr | throw <| IO.userError "cannot find section '.dynstr'"
  (rows.toList.filter (·.tag == tag)).mapM fun row => do
    let some name := ds.lookup row.value.toNat | throw <| IO.userError "string table index out of bounds"
    return name

def flagReplacePath (opts : Options) (path : String) : FlagRun Unit := do
  let st ← get
  let e := st.parsed.elf
  if (e.dynamic.getD #[]).countP (·.isRpathish) > 1 then
    flagStep (replaceMultiplePaths opts st.bytes e path) .path
  else
    flagStep (replacePathRows opts st.bytes e path) .path

/-- Transport elected occurrences by the writer's actual index map, checking
    each resulting selector and header rather than rediscovering an owner. -/
def cacheProgramReads (target : ElfFile) (nextIndex : Nat → Except String Nat)
    (reads : Array PathProgramRead) : Except String (Array PathProgramRead) := do
  reads.mapM fun read => do
    let index ← nextIndex read.index
    let some actual := target.phdrs[index]? | throw "cache edit lost a retained program record"
    if actual.write != read.header.write then throw "cache edit changed a retained program record"
    return {read with index}

def flagCacheStep (output : ByteArray) (nextIndex : Nat → Except String Nat) : FlagRun Unit := do
  let st ← get
  if output == st.bytes then return
  let target ← IO.ofExcept <| (parse output).mapError reprStr
  let poolReads ← IO.ofExcept <| cacheProgramReads target.elf nextIndex st.poolReads
  set {st with poolReads}
  flagStep (.ok (.bytes output))

def flagDropResolutionCache : FlagRun Unit := do
  let st ← get
  let e := st.parsed.elf
  let some note := (e.findIdxByName ResolutionCache.sectionName.toUTF8).bind (e.sections[·]?) | return
  let keep := fun (p : ProgramHeader) => !((p.type == Layout.PhType.PT_LOAD || p.type == Layout.PhType.PT_NOTE) &&
    p.offset == note.offset && p.filesz.val == note.encodedSize)
  let nextIndex := fun i => do
    let some p := e.phdrs[i]? | throw "retained program record index out of bounds"
    if !keep p then throw "cache invalidation conflicts with a retained program payload"
    return (e.phdrs.extract 0 i).countP keep
  let output ← IO.ofExcept (ResolutionCache.remove st.bytes e)
  flagCacheStep output nextIndex

def resolutionCachePageSize (opts : Options) (e : ElfFile) : Nat :=
  opts.pageSize.getD <|
    if [36902, 50, 8, 20, 21, 183, 191, 258].contains e.header.machine then 65536
    else if [2, 43].contains e.header.machine then 8192 else 4096

def flagRunActions (a : FlagArgs) (opts : Options) : FlagRun Unit := do
  let e := (← get).parsed.elf
  if a.has "--print-interpreter" then
    let some bytes := e.interp.bind Run.readInterpPath
      | throw <| IO.userError "cannot find section '.interp'. The input file is most likely statically linked"
    flagLine bytes
  if a.has "--print-os-abi" then IO.println (flagAbiName e.header.ident.osAbi)
  if let some name := a.value "--set-os-abi" then
    let abi ← flagAbi name
    if abi.encode != e.header.ident.osAbi.encode then
      -- EI_OSABI is a header byte independent of section layout.
      flagStep (.ok (.bytes ((← get).bytes.set! 7 abi.encode)))
  if e.header.objType == 3 && (a.has "--print-soname" || (a.value "--set-soname").isSome) then
    let soname := (← flagDynStrings e .soname).getLast?
    if a.has "--print-soname" then
      if let some s := soname then
        if !s.isEmpty then flagLine s
    if let some s := a.value "--set-soname" then
      if soname != some s.toUTF8 then
        let some ds := e.dynstr | throw <| IO.userError "cannot find section '.dynstr'"
        let (pool, dest) := ds.append s
        let i := finalTagIndex (e.dynamic.getD #[]) .soname
        let st ← get
        flagStep (putDynamicRow opts st.bytes st.parsed.elf i ⟨.soname, dest.toUInt64⟩ (some pool))
  if let some path := a.value "--set-interpreter" then
    if !path.isEmpty && (e.interp.bind Run.readInterpPath != some path.toUTF8) then
      if e.interp.isNone then throw <| IO.userError "cannot find section '.interp'"
      flagInterpreter opts path
  let current := (← get).parsed.elf
  -- objcopy --only-keep-debug keeps the name and replaces the section's type
  -- with SHT_NOBITS. Upstream returns before printing even an empty line.
  let noPathData := ((current.findIdxByName ".dynamic".toUTF8).bind (current.sections[·]?)).any
    (·.type == Layout.ShType.SHT_NOBITS)
  let pathRequested := !noPathData && (a.has "--print-rpath" || a.has "--shrink-rpath" || a.has "--remove-rpath"
    || (a.value "--set-rpath").isSome || (a.value "--add-rpath").isSome)
  let runpath ← if pathRequested then (·.getLast?) <$> flagDynStrings current .runpath else pure none
  let rpath ← if pathRequested then (·.getLast?) <$> flagDynStrings current .rpath else pure none
  let oldPath := runpath.orElse fun _ => rpath
  if !noPathData && a.has "--print-rpath" then
    flagLine (oldPath.getD {})
  if a.has "--print-execstack" then
    IO.println ("execstack: " ++ match Run.execstackState current with
      | some true => "X" | some false => "-" | none => "?")
  else if a.has "--clear-execstack" || a.has "--set-execstack" then
    let bytes := (← get).bytes
    let v ← IO.ofExcept (ClassView.view bytes)
    let out ← IO.ofExcept (v.placeStack bytes (!a.has "--clear-execstack") opts.pageSize)
    flagStep (.ok (.bytes out))
  if noPathData then pure ()
  else if a.has "--shrink-rpath" then
    match oldPath with
    | none => flagDropResolutionCache
    | some bytes =>
      let some old := String.fromUTF8? bytes | throw <| IO.userError "non-UTF-8 path cannot be shrunk"
      let prefixes := (a.value "--allowed-rpath-prefixes").map splitColonDelimited |>.getD []
      let path ← shrinkRpath old (Run.neededLibs current) current.header.machine prefixes
      if bytes != path.toUTF8 then flagDropResolutionCache
      flagReplacePath opts path
  else if a.has "--remove-rpath" then
    flagDropResolutionCache
    if oldPath.isSome then
      let st ← get
      flagStep (compactDynamicRows st.bytes st.parsed.elf (pure ·.isRpathish)) .path
  else if let some arg := (a.value "--set-rpath").orElse fun _ => a.value "--add-rpath" then
    let path ← if (a.value "--add-rpath").isSome then do
      let some old := String.fromUTF8? (oldPath.getD {}) | throw <| IO.userError "non-UTF-8 path cannot be appended"
      pure (if old.isEmpty then arg else old ++ ":" ++ arg)
    else pure arg
    let convert := if opts.forceRpath then runpath.isSome else rpath.isSome && runpath.isNone
    if oldPath != some path.toUTF8 then flagDropResolutionCache
    if convert || (!path.isEmpty || oldPath.isSome) && oldPath != some path.toUTF8 then
      flagReplacePath opts path
  if a.has "--print-needed" then
    for lib in ← flagDynStrings (← get).parsed.elf .needed do flagLine lib
  let st ← get
  let removal ← IO.ofExcept <| (removeNeededMany st.bytes st.parsed.elf (a.strings "--remove-needed")).mapError CliError.message
  if let .bytes _ := removal then
    flagDropResolutionCache
    if st.bytes == (← get).bytes then flagStep (.ok removal)
    else
      let current ← get
      flagStep (removeNeededMany current.bytes current.parsed.elf (a.strings "--remove-needed"))
  if !a.replacements.isEmpty then
    let st ← get
    let (target, invalidate) ← IO.ofExcept (NeededReplacement.plan st.parsed.elf a.replacements)
    if let some target := target then
      if invalidate then flagDropResolutionCache
      let current ← get
      let target ← if st.bytes == current.bytes then pure target else do
        let (next, _) ← IO.ofExcept (NeededReplacement.plan current.parsed.elf a.replacements)
        let some next := next | throw <| IO.userError "cache invalidation changed replacement applicability"
        pure next
      flagStep (.ok (.bytes (encodeEditWith opts.pageSize current.parsed.elf target))) .replaceNeeded
  if !(a.strings "--add-needed").isEmpty then
    flagDropResolutionCache
    flagStep (addNeededMany opts (← get).parsed.elf (a.strings "--add-needed"))
  let st ← get
  flagStep (clearVersionsMany st.bytes st.parsed.elf (a.strings "--clear-symbol-version")) .clearVersion
  if a.has "--no-default-lib" then
    let st ← get
    let rows := st.parsed.elf.dynamic.getD #[]
    let i := rows.findIdx? (·.tag == .flags1)
    let flags := (i.bind (rows[·]?)).map (·.value) |>.getD 0
    let requested := DynamicSection.noDefaultLibFlags flags
    if flags != requested then
      flagStep (putDynamicRow opts st.bytes st.parsed.elf i ⟨.flags1, requested⟩)
  if a.has "--add-debug-tag" then
    let st ← get
    if !(st.parsed.elf.dynamic.getD #[]).any (·.tag == .debug) then
      flagStep (putDynamicRow opts st.bytes st.parsed.elf none ⟨.debug, 0⟩)
  if a.has "--build-resolution-cache" then
    let st ← get
    let result ← ResolutionCache.build st.bytes st.parsed.elf (resolutionCachePageSize opts st.parsed.elf)
    let (output, warning) ← IO.ofExcept result
    if let some text := warning then IO.eprintln text
    let hasPhdr := st.parsed.elf.phdrs.any (·.type == Layout.PhType.PT_PHDR)
    flagCacheStep output (fun i => .ok (i + if hasPhdr then 0 else 1))
  if a.has "--rename-dynamic-symbols" then flagStep (renameMany opts (← get).parsed.elf a.renames) .rename

def publishFlagFile (a : FlagArgs) (opts : Options) (path : System.FilePath)
    (input out : ByteArray) : IO Unit := do
  if out != input || (a.value "--output").isSome then
    let dest := opts.outputPath.getD path
    let newFile := !(← dest.pathExists)
    IO.FS.writeBinFile dest out
    if newFile && !System.Platform.isWindows then
      let chmod ← IO.Process.output { cmd := "chmod", args := #["+x", "--", dest.toString] }
      if chmod.exitCode != 0 then throw <| IO.userError chmod.stderr

def classFlags (a : FlagArgs) : Bool :=
  a.replacements.isEmpty && a.renames.isEmpty &&
    a.flags.all (fun s => ["--print-interpreter", "--print-os-abi", "--print-soname",
      "--print-rpath", "--print-needed", "--print-execstack", "--clear-execstack",
      "--set-execstack", "--debug", "--no-sort", "--no-clobber-old-sections",
      "--force-rpath", "--no-default-lib"].contains s) &&
    a.values.all (fun (s,_) => ["--set-os-abi", "--set-interpreter", "--page-size",
      "--output", "--allowed-rpath-prefixes"].contains s)

/-- Run the common, fixed-extent operations against the class-selected
    interpretation. The on-disk file is published only after all actions. -/
def classActions (a : FlagArgs) (input : ByteArray) : IO ByteArray := do
  let v ← IO.ofExcept (ClassView.view input)
  let mut out := input
  if a.has "--print-interpreter" then flagLine (← IO.ofExcept (v.interpreter out))
  if a.has "--print-os-abi" then IO.println (flagAbiName (OsAbi.ofByte out[7]!))
  if let some name := a.value "--set-os-abi" then
    let abi ← flagAbi name
    if abi.encode != out[7]! then
      let cell := ClassView.Span.mk 7 1
      unless !v.pht.overlaps cell && !v.sht.overlaps cell && v.exclusive cell do
        throw <| IO.userError "EI_OSABI overlaps another ELF record"
      out := out.set! 7 abi.encode
  let dynamic := a.has "--print-rpath" || a.has "--print-needed" ||
    (a.has "--print-soname" && v.objType == 3)
  let refs ← if dynamic then IO.ofExcept (v.dynamicStrings out) else pure #[]
  let strings := fun (tag : Nat) => refs.toList.filterMap fun (kind,s) =>
    if kind == tag then some s else none
  if a.has "--print-soname" && v.objType == 3 then
    if let some s := (strings 14).getLast? then
      unless s.isEmpty do flagLine s
  if let some text := a.value "--set-interpreter" then
    unless text.isEmpty do out ← IO.ofExcept (v.setInterpreter out text.toUTF8)
  if a.has "--print-rpath" then
    let dyn ← IO.ofExcept (v.section out ".dynamic")
    if dyn.kind != 8 then flagLine (((strings 29).getLast?.orElse fun _ => (strings 15).getLast?).getD {})
  if a.has "--print-execstack" then
    IO.println ("execstack: " ++ match v.stack with
      | some p => if p.flags % 2 == 1 then "X" else "-"
      | none => "?")
  else if a.has "--clear-execstack" || a.has "--set-execstack" then
    out ← IO.ofExcept (v.placeStack out (!a.has "--clear-execstack") ((a.value "--page-size").bind String.toNat?))
  if a.has "--print-needed" then
    for name in strings 1 do flagLine name
  if a.has "--no-default-lib" then out ← IO.ofExcept (ClassView.setNoDefaultLib out)
  let _ ← IO.ofExcept (ClassView.view out)
  return out

def flagFile (a : FlagArgs) (opts : Options) (path : System.FilePath) : IO Unit := do
  let input ← IO.FS.readBinFile path
  let foreign := input[4]? == some 1 || input[5]? == some 2
  if foreign && a.replacements.isEmpty && a.renames.isEmpty &&
      a.flags.all (fun k => ["--debug","--no-sort","--no-clobber-old-sections","--remove-rpath",
        "--print-needed","--print-rpath"].contains k) &&
      a.values.all (fun (k,_) => ["--add-needed","--remove-needed","--output","--page-size"].contains k) &&
      ((a.value "--add-needed").isSome || (a.value "--remove-needed").isSome || a.has "--remove-rpath") then
    if a.has "--print-needed" || a.has "--print-rpath" then
      let v ← IO.ofExcept (ClassView.view input)
      let refs ← IO.ofExcept (v.dynamicStrings input)
      if a.has "--print-rpath" then
        let paths := refs.filterMap fun (tag,text) => if tag == 29 then some text else none
        let paths := if paths.isEmpty then
          refs.filterMap fun (tag,text) => if tag == 15 then some text else none
          else paths
        flagLine (paths.toList.getLast?.getD {})
      if a.has "--print-needed" then
        for (tag,text) in refs do
          if tag == 1 then flagLine text
    let removed ← IO.ofExcept (ClassView.removeDynamicStrings input (a.strings "--remove-needed")
      (a.has "--remove-rpath"))
    let out ← IO.ofExcept (ClassView.addDynamicNeeded removed (a.strings "--add-needed")
      (opts.pageSize.getD 4096) (a.has "--no-clobber-old-sections"))
    return ← publishFlagFile a opts path input out
  -- These controls have no further target writes. The selected realization
  -- preserves every unrelated header and observes all file-backed payloads.
  if let some requested := a.value "--set-interpreter" then
    if a.flags.all (fun k => ["--debug", "--no-sort", "--no-clobber-old-sections"].contains k) &&
        a.values.all (fun (k, _) => ["--set-interpreter", "--output", "--page-size"].contains k) &&
        a.renames.isEmpty && a.replacements.isEmpty then
      if let .ok v := ClassView.view input then
        if let some bytes ← IO.ofExcept (v.rebindInterpreter? input requested.toUTF8) then
          if !foreign && bytes != input then
            let target ← IO.ofExcept <| (parse bytes).mapError reprStr
            if let .error e := validateElfFile target.elf (preservedEmptySegments := true) then
              throw <| IO.userError s!"validate: {e.message}"
          return ← publishFlagFile a opts path input bytes
  if a.replacements.isEmpty && a.renames.isEmpty &&
      a.flags.all (fun key => ["--debug","--force-rpath","--no-sort","--no-clobber-old-sections",
        "--shrink-rpath"].contains key) &&
      a.values.all (fun (key,_) => ["--set-rpath","--set-interpreter","--output","--page-size",
        "--allowed-rpath-prefixes"].contains key) then
    let mut request := a.value "--set-rpath"
    if a.has "--shrink-rpath" && foreign then
      let v ← IO.ofExcept (ClassView.view input)
      let refs ← IO.ofExcept (v.dynamicStrings input)
      let utf8 : ByteArray → IO String := fun s => match String.fromUTF8? s with
        | some str => pure str
        | none => throw <| IO.userError "invalid path UTF-8"
      let last := fun (tag : Nat) => (refs.filter (fun (k,_) => k == tag)).back?.map Prod.snd
      if let some old := (last 29).orElse (fun _ => last 15) then
        let libs ← (refs.toList.filterMap (fun (k,s) => if k == 1 then some s else none)).mapM utf8
        -- The C++ comparison interprets both e_machine words in the source
        -- byte order. Comparing the same raw little-endian view of both words
        -- gives this equality even when the two EI_DATA values differ.
        request := some (← shrinkRpath (← utf8 old) libs (Reader.readU16 input 18)
          ((a.value "--allowed-rpath-prefixes").map splitColonDelimited |>.getD []))
      else
        if (v.section input ".note.nixos.ldcache").isOk then
          throw <| IO.userError "cache invalidation required"
        let ip := (a.value "--set-interpreter").getD ""
        let out ← if ip.isEmpty then pure input else IO.ofExcept (v.setInterpreter input ip.toUTF8)
        return ← publishFlagFile a opts path input out
    if let some requested := request then
      if foreign || !a.has "--shrink-rpath" then
        let result := ClassView.setClassPath input requested.toUTF8 opts.forceRpath
          ((a.value "--set-interpreter").map String.toUTF8) (opts.pageSize.getD 4096)
          (a.has "--no-clobber-old-sections")
        match result with
        | .ok out =>
          if foreign || ((parse input).isOk && (validateBytes out).isOk) then
            Patchelf.Log.debug "using class-indexed DYNAMIC path realization"
            return ← publishFlagFile a opts path input out
        | .error why => if foreign then throw <| IO.userError why
  let fixedOnly := (a.value "--set-interpreter").isNone && !a.has "--set-execstack" && !a.has "--clear-execstack"
  if classFlags a && (foreign || (fixedOnly && !a.has "--no-default-lib")) then
    if !foreign then
      let _ ← IO.ofExcept <| (parse input).mapError fun e => s!"parse failed: {repr e}"
    let out ← classActions a input
    if !foreign && out != input then
      if let .error e := validateBytes out then throw <| IO.userError s!"validate: {e.message}"
    return ← publishFlagFile a opts path input out
  let pe ← IO.ofExcept <| (parse input).mapError fun e => s!"parse failed: {repr e}"
  if pe.elf.header.objType != 2 && pe.elf.header.objType != 3 then
    throw <| IO.userError "wrong ELF type"
  let retained := if a.has "--no-clobber-old-sections" then some [] else none
  let poolReads := pathProgramReads input pe.elf
  let parts := FileTrailer.split input pe.elf
  let (_, result) ← (flagRunActions a opts).run ⟨parts.body, pe, retained, poolReads⟩
  let out ← IO.ofExcept (FileTrailer.restore input pe.elf parts result.bytes)
  if out != input then
    if let .error e := validateBytes out then throw <| IO.userError s!"validate: {e.message}"
  publishFlagFile a opts path input out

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
    | .help => IO.eprint (flagHelp ++ "\nFor subcommand usage, run `patchelf help`.\n")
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
