module

public import Patchelf.CLI.FlagArgs
public import Patchelf.CLI.Maps
public import Patchelf.CLI.RenameNames
public import Patchelf.CLI.OldSections
public import Patchelf.Elf.ResolutionCacheIO
public import Patchelf.CLI.PathRows
public import Patchelf.Elf.ClassDynamicFlags
public import Patchelf.Elf.ClassInterpRepair
public import Patchelf.Elf.MipsRuntime
public import Patchelf.Elf.PrintedRunpath
public import Patchelf.Elf.ClassPathSlot
public import Patchelf.Elf.NeededSpelling
public import Patchelf.Elf.ClassSoname
public import Patchelf.Elf.ClassNeeded
public import Patchelf.Elf.StoredRunpathStop
public import Patchelf.Elf.RuntimePathStop
public import Patchelf.Elf.MappedPathStop
public import Patchelf.CLI.PathOccurrences
public import Patchelf.Elf.PathDynamicAdvance
public import Patchelf.Elf.PathlessMemory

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
  let space := fun (c : Char) => c.isWhitespace || c.toNat == 11 || c.toNat == 12
  let name := ((s.toSlice.dropWhile space).dropEndWhile space).toString.toLower
  let aliases := [("system-v", 0), ("sysv", 0), ("gnu", 3), ("gnu-hurd", 4), ("hurd", 4)]
  let codes := aliases ++ abiNames.map fun (n, v) => (v.toLower, n)
  let some code := codes.lookup name | throw <| IO.userError "unrecognized OS ABI"
  return OsAbi.ofByte code

/-- Each consecutive action reads the preceding result. No partially updated file is published. -/
structure FlagFileState extends ProgramEditSource where
  retained : Option OldSections.History
  notes : Option ClassView.NoteFrame := none

abbrev FlagRun := StateT FlagFileState IO

def flagStep (r : Except CliError RunResult) (edit : OldSections.Edit := .other)
    (nextIndex : Option (Nat → Except String Nat) := none) (setInterp : Option ByteArray := none) : FlagRun Unit := do
  if let .ok (.cacheEdited _ expected) := r then
    modify fun st => {st with notes := st.notes.orElse (fun _ => some expected)}
  match r with
  | .error e => throw <| IO.userError e.message
  | .ok .silent => pure ()
  | .ok (.print s) => IO.println s
  | .ok (.bytes bs) | .ok (.cacheEdited bs _) =>
    let prev ← get
    if bs == prev.bytes && setInterp.isNone then return
    let next ← IO.ofExcept <| (prev.toProgramEditSource.step bs (edit == .path) nextIndex setInterp).mapError CliError.message
    if let some history := prev.retained then
      let (restored, history) ← IO.ofExcept <|
        (OldSections.retain history edit prev.bytes next.bytes prev.parsed.elf next.parsed.elf).mapError CliError.message
      if edit == .path && restored != next.bytes then
        IO.ofExcept (ClassView.retainRuntimeRelocations prev.bytes restored)
      let parsed ← IO.ofExcept <| (parse restored).mapError parseErrorMessage
      set {prev with toProgramEditSource := {next with bytes := restored, parsed}, retained := some history}
    else set {prev with toProgramEditSource := next}

def flagLine (bytes : ByteArray) : IO Unit := do
  (← IO.getStdout).write (bytes.push 10)

/-- Emit each valid dependency as it is reached, even when a later offset fails. -/
def printNeededLines (v : ClassView.View) (bytes : ByteArray) : IO Unit := do
  for row in ← IO.ofExcept (v.printedNeeded bytes) do flagLine (← IO.ofExcept row)

def flagDynStrings (e : ElfFile) (tag : DynTag) : IO (List ByteArray) :=
  IO.ofExcept (Run.dynStrings e tag)

def flagPathResult (opts : Options) (st : FlagFileState) (path : ByteArray) :
    Except CliError RunResult := do
  if let some expected := st.notes then
    if let some out := cacheFreePath? opts st.bytes path st.retained.isSome expected then
      return .bytes out
  let e := st.parsed.elf
  let paths := (e.dynamic.getD #[]).filter (·.isRpathish)
  let tag := if opts.forceRpath then DynTag.rpath else .runpath
  let fittingConversion := paths.any fun row => row.tag != tag &&
    (e.dynstr.bind (·.lookup row.value.toNat)).any (fun old => path.size ≤ old.size)
  if paths.size > 1 || fittingConversion then
    replaceMultiplePathsBytes opts st.bytes e path
  else replacePathRowsBytes opts st.bytes e path

def flagReplacePathBytes (opts : Options) (path : ByteArray) : FlagRun Unit := do
  flagStep (flagPathResult opts (← get) path) .path

def flagDropResolutionCache : FlagRun Unit := do
  let st ← get
  let (out,indices,frame) ← IO.ofExcept (ResolutionCache.prepareEdit st.bytes st.parsed.elf)
  let action := match frame with
    | some retained => RunResult.cacheEdited out retained
    | none => .bytes out
  flagStep (.ok action) .other (some indices)

/-- Apply the path operation independently to every acquired table. A present
path with unreadable text can still be removed. -/
def checkRemoval (src out : ByteArray) (roles : Option ClassView.PathNameSource) :
    Except String Unit := do
  if let some source := roles then
    let target ← if src == out then pure (some source.meaning) else ClassView.pathNameRoles out
    unless target == some source.meaning.withoutPaths do
      throw "path removal differs in an elected dynamic role"

/-- First retain the original placement, then try all mapped tables and an
advanced DYNAMIC start against the same original request. -/
def chooseRemoval (src : ByteArray) (roles : Option ClassView.PathNameSource)
    (preferred : Except String ByteArray) : Except String ByteArray := do
  let check := fun out => do checkRemoval src out roles; return out
  match preferred >>= check with
  | .ok out => return out
  | .error reason =>
    let some source := roles | throw reason
    if let .ok out := ClassView.MappedPathStop.remove src source >>= check then return out
    if let .ok out := ClassView.advanceLeadingPath src >>= check then return out
    throw reason

inductive RemovalEvidence where
  | registered (roles : Option ClassView.PathNameSource)
  | pathlessMemory
  | separateDebug

def removalEvidence (src : ByteArray) : Except String RemovalEvidence :=
  match ClassView.pathNameSource src with
  | .ok roles => .ok (.registered roles)
  | .error why =>
    if why == "unterminated dynamic table" && (ClassView.pathlessMemory src).isOk then .ok .pathlessMemory
    else if (ClassView.separateDebugPath src).isOk then .ok .separateDebug
    else .error why

def RemovalEvidence.check (e : RemovalEvidence) (src out : ByteArray) : Except String Unit :=
  match e with
  | .separateDebug => ClassView.separateDebugPath out
  | .registered roles => checkRemoval src out roles
  | .pathlessMemory => ClassView.need (src == out) "memory-bounded path absence licenses only identity"

def RemovalEvidence.choose (e : RemovalEvidence) (src : ByteArray) (preferred : Except String ByteArray) :=
  match e with
  | .registered roles => chooseRemoval src roles preferred
  | .pathlessMemory | .separateDebug => .ok src

def resolutionCachePageSize (opts : Options) (e : ElfFile) : Nat :=
  opts.pageSize.getD <|
    if [36902, 50, 8, 20, 21, 183, 191, 258].contains e.header.machine then 65536
    else if [2, 43].contains e.header.machine then 8192 else 4096

/-- Upstream prints the named section minus its last byte via printf("%s").
    This query is meaningful independently of the kernel's PT_INTERP. -/
def printInterpreterSection (bytes : ByteArray) : IO Unit :=
  flagLine (InterpSection.visible (bytes.extract 0 (bytes.size - 1)))

/-- Query the bytes reached by preceding actions, before path mutation. -/
def printPathBytes (bytes : ByteArray) : IO Unit := do
  if let some text ← IO.ofExcept (ClassView.PrintPath.read bytes) then flagLine text

def flagRunActions (a : FlagArgs) (opts : Options) (ordinaryPath : Bool := false) : FlagRun Unit := do
  let e := (← get).parsed.elf
  if a.has "--print-interpreter" then
    let some bytes := e.interp
      | throw <| IO.userError "cannot find section '.interp'. The input file is most likely statically linked"
    printInterpreterSection bytes
  if a.has "--print-os-abi" then IO.println (flagAbiName e.header.ident.osAbi)
  if let some name := a.value "--set-os-abi" then
    let abi ← flagAbi name
    if abi.encode != e.header.ident.osAbi.encode then
      -- EI_OSABI is a header byte independent of section layout.
      flagStep (.ok (.bytes ((← get).bytes.set! 7 abi.encode)))
  if e.header.objType == 3 && (a.has "--print-soname" || (a.bytesValue "--set-soname").isSome) then
    let soname := (← flagDynStrings e .soname).getLast?
    if a.has "--print-soname" then
      if let some s := soname then
        if !s.isEmpty then flagLine s
    if let some s := a.bytesValue "--set-soname" then
      if soname != some s then
        let some ds := e.dynstr | throw <| IO.userError "cannot find section '.dynstr'"
        let dest := ds.bytes.size
        let pool := (ds.appendPathBytes s).toTable
        let i := finalTagIndex (e.dynamic.getD #[]) .soname
        let st ← get
        flagStep (putDynamicRow opts st.bytes st.parsed.elf i ⟨.soname, dest.toUInt64⟩ (some pool))
  if let some path := a.bytesValue "--set-interpreter" then
    let current := ← get
    let already := current.parsed.elf.interp == some (path.push 0) &&
      current.parsed.elf.phdrs.all fun ph => ph.type != Patchelf.Elf.Layout.PhType.PT_INTERP ||
        Patchelf.Elf.programInterpreterDesignates current.bytes ph (Patchelf.Elf.InterpSection.visible path)
    if !path.isEmpty && !already then
      if e.interp.isNone then throw <| IO.userError "cannot find section '.interp'"
      flagStep (RunResult.bytes <$> interpreterBytes opts current.bytes current.parsed.elf path) (setInterp := some path)
  let current := (← get).parsed.elf
  -- objcopy --only-keep-debug keeps the name and replaces the section's type
  -- with SHT_NOBITS. Upstream returns before printing even an empty line.
  let namedNoPathData := ((current.findIdxByName ".dynamic".toUTF8).bind (current.sections[·]?)).any
    (·.type == Layout.ShType.SHT_NOBITS)
  let noPathData := namedNoPathData && (current.header.machine != 183 ||
    (ClassView.separateDebugPath (← get).bytes).isOk)
  if a.has "--print-rpath" then
    printPathBytes (← get).bytes
  let pathRequested := !noPathData && (a.has "--shrink-rpath" || a.has "--remove-rpath"
    || (a.pathValue "--set-rpath").isSome || (a.pathValue "--add-rpath").isSome)
  let runpath ← if pathRequested then (·.getLast?) <$> flagDynStrings current .runpath else pure none
  let rpath ← if pathRequested then (·.getLast?) <$> flagDynStrings current .rpath else pure none
  let oldPath := runpath.orElse fun _ => rpath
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
      let prefixes := a.shrinkPrefixes
      let path ← ShrinkPath.shrink bytes (← flagDynStrings current .needed) current.header.machine prefixes
      if bytes != path then flagDropResolutionCache
      flagReplacePathBytes opts path
  else if a.has "--remove-rpath" then
    flagDropResolutionCache
    let st ← get
    let evidence ← IO.ofExcept (removalEvidence st.bytes)
    match evidence.choose st.bytes (ClassView.removeRuntimePaths st.bytes) with
    | .ok out => flagStep (.ok (.bytes out)) .path
    | .error _ =>
      if oldPath.isSome then
        flagStep (compactDynamicRows st.bytes st.parsed.elf (pure ·.isRpathish)) .path
    let after := (← get).bytes
    IO.ofExcept (evidence.check st.bytes after)
  else if let some arg := (a.pathValue "--set-rpath").orElse fun _ => a.pathValue "--add-rpath" then
    let path := if (a.pathValue "--add-rpath").isSome then appendPathComponent (oldPath.getD {}) arg else arg
    let convert := if opts.forceRpath then runpath.isSome else rpath.isSome && runpath.isNone
    let original := (← get).bytes
    let someEdit := (a.pathValue "--add-rpath").isNone
    let basis ← if someEdit && !ordinaryPath then IO.ofExcept (PathOccurrences.evidence original path opts.forceRpath)
      else pure (.registered none)
    if let .registered (some source) := basis then
      let before := ClassView.MappedPathSet.normalize source.meaning
      let expected ← IO.ofExcept (PathOccurrences.goal original source path opts.forceRpath)
      if before != expected || path.data.contains 0 then
        let searchTexts := ClassView.MappedPathSet.mapStrings fun refs =>
          (ClassView.MappedPathSet.paths refs).map fun (_,value) => (29,value)
        if searchTexts before != searchTexts expected then flagDropResolutionCache
        let st ← get
        let currentRoles ← if st.bytes == original then pure (some source) else IO.ofExcept (ClassView.pathNameSource st.bytes)
        let write := fun page => do
          match ← (flagPathResult {opts with pageSize := page} st path).mapError CliError.message with
          | .bytes bytes => return bytes
          | _ => throw "expected search-path bytes"
        let out ← IO.ofExcept ((PathOccurrences.Evidence.registered currentRoles).place st.bytes path opts.forceRpath opts.pageSize write)
        flagStep (.ok (.bytes out)) .path
      let _ ← IO.ofExcept (PathOccurrences.check original source path opts.forceRpath (← get).bytes)
    else if let .registered none := basis then
      if oldPath != some path then flagDropResolutionCache
      if convert || (!path.isEmpty || oldPath.isSome) && oldPath != some path then
        flagReplacePathBytes opts path
  if a.has "--print-needed" then
    let bytes := (← get).bytes
    let v ← IO.ofExcept (ClassView.view bytes)
    printNeededLines v bytes
  let st ← get
  let removal ← IO.ofExcept <| (removeNeededManyBytes st.bytes st.parsed.elf (a.byteStrings "--remove-needed")).mapError CliError.message
  if let .bytes _ := removal then
    flagDropResolutionCache
    if st.bytes == (← get).bytes then flagStep (.ok removal)
    else
      let current ← get
      flagStep (removeNeededManyBytes current.bytes current.parsed.elf (a.byteStrings "--remove-needed"))
  if !a.replacements.isEmpty then
    let st ← get
    if let some request ← IO.ofExcept (NeededReplacement.request st.bytes st.parsed.elf a.replacements) then
      if request.invalidate then flagDropResolutionCache
      let current ← get
      let out ← IO.ofExcept (request.apply current.bytes current.parsed.elf opts.pageSize)
      flagStep (.ok (.bytes out)) .replaceNeeded
      let retained := (← get).bytes
      if retained != out then IO.ofExcept (request.check retained)
  if !(a.byteStrings "--add-needed").isEmpty then
    flagDropResolutionCache
    flagStep (addNeededManyBytes opts (← get).parsed.elf (a.byteStrings "--add-needed"))
  let st ← get
  flagStep (clearVersionsManyBytes st.bytes st.parsed.elf (a.byteStrings "--clear-symbol-version")) .clearVersion
  if a.has "--no-default-lib" then
    let st ← get
    let rows := st.parsed.elf.dynamic.getD #[]
    if (ClassView.flagPositions rows (·.tag == .flags1)).length > 1 then
      let out ← IO.ofExcept (ClassView.setNoDefaultLib st.bytes)
      flagStep (.ok (.bytes out))
    else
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
    flagStep (.ok (.bytes output)) .other (some fun i => .ok (i + if hasPhdr then 0 else 1))
  if a.has "--rename-dynamic-symbols" then
    let st ← get
    let planned ← IO.ofExcept ((renamedSymbols st.parsed.elf a.renames).mapError CliError.message)
    if let some after := planned then
      let ordinary := encodeEditWith opts.pageSize st.parsed.elf after
      let output ← if a.has "--remove-rpath" && !a.has "--shrink-rpath" then
        match checkRenamedNames st.bytes ordinary st.parsed.elf after with
        | .ok () => pure ordinary
        | .error _ => IO.ofExcept (renameInStoredPool st.bytes st.parsed.elf after a.renames)
        else pure ordinary
      flagStep (.ok (.bytes output)) .rename

def FlagArgs.editsSearchPath (a : FlagArgs) : Bool :=
  a.has "--remove-rpath" || a.has "--shrink-rpath" ||
    (a.pathValue "--set-rpath").isSome || (a.pathValue "--add-rpath").isSome

def FlagArgs.interpreterOnly (a : FlagArgs) : Bool :=
  a.flags.all (fun k => ["--debug", "--no-sort", "--no-clobber-old-sections"].contains k) &&
        a.values.all (fun (k, _) => ["--set-interpreter", "--output", "--page-size"].contains k) &&
        a.renames.isEmpty && a.replacements.isEmpty

open ClassView in
/-- License the two address fields changed by a fitting retarget against
    independent program memory payloads, including effective rounded aliases. -/
def checkedInterpreterRetarget (source : ByteArray) : Except String ByteArray := do
  let v ← view source
  let out ← v.retargetInterpreter source
  let f := v.format
  let i ← uniqueIndex v.segments (fun p => p.kind == 3) "interpreter segment"
  let fields := [Slot.address,.physicalAddress].map (f.program.locate · (v.phBase i))
  let row := fun j => f.field source f.program (v.phBase j)
  for (_, layers, origins) in ← phtWorlds v row .linuxMain do
    for origin in origins do
      let table := Span.mk origin v.pht.len
      need (table.within source.size && (table == v.pht || table.bytes source == table.bytes out))
        "retarget changes an independently mapped program table"
      let mut payloads := []
      for j in [:v.segments.size] do
        let p := f.field source f.program (origin+j*f.program.size)
        if ![0,1,3].contains (p .kind) && !(p .kind == 6 &&
            (Span.mk (p .offset) (p .fileSize)) == v.pht) then
          payloads := ⟨p .address,p .memorySize⟩ :: payloads
      let reads ← mappedObjectReads layers source.size payloads fields
      need (reads.all fun b => b.bytes source == b.bytes out) "retarget changes a mapped program payload"
  return out

def publishFlagFile (a : FlagArgs) (opts : Options) (path : System.FilePath)
    (input out : ByteArray) (roleGoal : Option (List (Array (Nat × ByteArray))) := none) : IO Unit := do
  let out ← if (a.bytesValue "--set-interpreter").isSome || a.editsSearchPath then
    IO.ofExcept (ClassView.retainStartupTable input out opts.pageSize) else pure out
  if a.editsSearchPath && out != input then
    IO.ofExcept do
      unless (← ClassView.osPathPayloads input) == (← ClassView.osPathPayloads out) do
        throw "search-path edit changes an OS-specific program payload"
  if a.has "--remove-rpath" && !a.has "--shrink-rpath" then
    let observed ← IO.ofExcept (removalEvidence input)
    if a.renames.isEmpty && a.replacements.isEmpty && ["--add-needed","--remove-needed","--set-soname"].all
        (fun k => (a.bytesValue k).isNone) then
      IO.ofExcept (observed.check input out)
    else if let .registered (some original) := observed then
      let expected ← if a.renames.isEmpty then pure original.meaning.symbols else do
        let parsed ← IO.ofExcept ((parse input).mapError parseErrorMessage)
        let planned ← IO.ofExcept ((renamedSymbols parsed.elf a.renames).mapError CliError.message)
        let goal ← IO.ofExcept (renameNamesGoal input parsed.elf (planned.getD parsed.elf))
        pure (goal.getD original.meaning.symbols)
      let target ← if out == input then pure (some original.meaning)
        else IO.ofExcept (ClassView.pathNameRoles out)
      unless target.any (fun m => m == m.withoutPaths && m.symbols == expected) do
        throw <| IO.userError "published path or symbol names differ after compound removal"
    else IO.ofExcept (observed.check input out)
  if let some path := a.pathValue "--set-rpath" then
    if !a.has "--remove-rpath" && !a.has "--shrink-rpath" && (a.pathValue "--add-rpath").isNone then
      let basis ← IO.ofExcept (PathOccurrences.evidence input path opts.forceRpath)
      if let .memoryIdentity := basis then
        unless input == out do throw <| IO.userError "extended path observation permits only unchanged bytes"
      else if let .separateDebug := basis then
        IO.ofExcept (ClassView.separateDebugPath out)
      else if let .registered (some source) := basis then
        unless ClassView.MappedPathSet.hasRequestRole source path do
          throw <| IO.userError "no acquired DYNAMIC for requested path"
        let some emitted ← IO.ofExcept (ClassView.pathNameSource out) | throw <| IO.userError "missing published path roles"
        IO.ofExcept (PathOccurrences.checkCounted input source emitted path opts.forceRpath)
        let wanted := a.byteStrings "--clear-symbol-version"
        let words ← if wanted.isEmpty then pure [] else do
          let original ← IO.ofExcept (ClassView.symbolVersionSource input)
          pure (original.words wanted)
        IO.ofExcept (ClassView.PathVersionNeeds.checkAfter input source out emitted a.replacements ⟨wanted,words⟩)
        if out != input then
          IO.ofExcept do
            let before ← ClassView.MappedPathSet.initialObjectsAt input source
            let after ← ClassView.MappedPathSet.initialObjectsAt out emitted
            ClassView.MappedPathSet.retainObjectValues input out before after
        let target := emitted.meaning
        let mut expected ← IO.ofExcept (PathOccurrences.goal input source path opts.forceRpath)
        if !a.renames.isEmpty then
          let parsed ← IO.ofExcept ((parse input).mapError parseErrorMessage)
          if let some renamed ← IO.ofExcept ((renamedSymbols parsed.elf a.renames).mapError CliError.message) then
            let goal ← IO.ofExcept (renameNamesGoal input parsed.elf renamed)
            expected := {expected with symbols := goal.getD expected.symbols}
        let kept := fun (refs : ClassView.PathStrings) => refs.filter fun (tag,_) =>
          !(tag == 1 && (!a.replacements.isEmpty || (a.bytesValue "--add-needed").isSome ||
            (a.bytesValue "--remove-needed").isSome)) && !(tag == 14 && (a.bytesValue "--set-soname").isSome)
        unless ClassView.MappedPathSet.mapStrings kept (ClassView.MappedPathSet.normalize target) ==
            ClassView.MappedPathSet.mapStrings kept expected do
          throw <| IO.userError "published search path or retained names differ from the request"
  let out ← match a.bytesValue "--set-interpreter" with
    | some interp => do
      if interp.isEmpty then pure out else
        match ClassView.checkInterpreterNames input out interp with
        | .ok () => pure out
        | .error why =>
          unless a.interpreterOnly do throw <| IO.userError why
          let repaired := do
            let adjusted ← checkedInterpreterRetarget out
            let published ← ClassView.retainStartupTable input adjusted opts.pageSize
            ClassView.checkInterpreterNames input published interp
            return published
          IO.ofExcept (repaired.mapError fun _ => why)
    | none => pure out
  let requested := a.pathValue "--set-rpath"
  if let some expected := roleGoal then
    IO.ofExcept do
      let v ← ClassView.view out
      ClassView.need ((← v.stringRoles out) == expected) "published search path differs from its role request"
  else if requested.isSome != a.has "--remove-rpath" && !a.has "--shrink-rpath" &&
      (a.pathValue "--add-rpath").isNone &&
      ["--add-needed","--remove-needed"].all (fun k => (a.bytesValue k).isNone) &&
      (a.bytesValue "--set-soname").isNone then
    let target := requested.map fun text => (if opts.forceRpath then 15 else 29, text)
    IO.ofExcept (ClassView.checkPathStringRoles input out target a.replacements)
  else if a.editsSearchPath then
    if out != input then
      let readsOld := a.has "--shrink-rpath" || (a.pathValue "--add-rpath").isSome
      IO.ofExcept (if readsOld then ClassView.agreeI386Strings input
        else ClassView.agreeI386RetainedStrings input)
    IO.ofExcept (ClassView.agreeI386Strings out)
  if out != input || (a.value "--output").isSome then
    let dest := opts.outputPath.getD path
    let newFile := !(← dest.pathExists)
    IO.FS.writeBinFile dest out
    if newFile && !System.Platform.isWindows then
      let chmod ← IO.Process.output { cmd := "chmod", args := #["+x", "--", dest.toString] }
      if chmod.exitCode != 0 then throw <| IO.userError chmod.stderr

/-- Find a symbol whose record and unnamed section header survived at the
    same indices on both sides of a path edit. -/
def keptUnnamedSymbol? (input out : ByteArray) : Option Nat := do
  let src ← (ClassView.view input).toOption
  let names ← src.sections[src.names]?
  let unnamed := fun (bytes : ByteArray) (names s : ClassView.Section) =>
    s.name == 0 || (s.name < names.file.len && bytes[names.file.pos+s.name]? == some 0)
  guard (src.sections.toList.drop 1 |>.any (unnamed input names))
  let dst ← (ClassView.view out).toOption
  let newNames ← dst.sections[dst.names]?
  guard (src.format == dst.format)
  let paths (v : ClassView.View) (b : ByteArray) : Except String (Array (Nat × ByteArray)) := do
    return (← ClassView.runtimeStrings v b).filter fun (tag,_) => tag == 15 || tag == 29
  guard ((← (paths src input).toOption) != (← (paths dst out).toOption))
  let size := src.format.symbol.size
  for (table,i) in src.sections.toList.zipIdx do
    if table.kind != 2 && table.kind != 11 then continue
    let some target := dst.sections[i]? | continue
    if target.kind != table.kind || target.file.len != table.file.len ||
        table.file.len % size != 0 ||
        src.format.field input src.format.sectionTable (src.shBase i) .entrySize != size ||
        dst.format.field out dst.format.sectionTable (dst.shBase i) .entrySize != size then continue
    for j in [:table.file.len/size] do
      let atOld := table.file.pos + j*size
      let atNew := target.file.pos + j*size
      let idx := src.format.field input src.format.symbol atOld .link
      let some owner := src.sections[idx]? | continue
      let some newOwner := dst.sections[idx]? | continue
      if idx == 0 || idx ≥ 0xff00 || !unnamed input names owner || !unnamed out newNames newOwner then continue
      let hsize := src.format.sectionTable.size
      if input.toByteSlice atOld (atOld+size) == out.toByteSlice atNew (atNew+size) &&
          input.toByteSlice (src.shBase idx) (src.shBase idx+hsize) ==
            out.toByteSlice (dst.shBase idx) (dst.shBase idx+hsize) then
        return idx
  none

def FlagArgs.ordinaryPathSet (a : FlagArgs) : Bool :=
  (a.pathValue "--set-rpath").isSome && a.replacements.isEmpty && a.renames.isEmpty &&
    a.flags.all (fun k => ["--debug","--force-rpath","--no-sort","--no-clobber-old-sections"].contains k) &&
    a.values.all (fun (k,_) => ["--set-rpath","--output","--page-size"].contains k)

/-- A mode-only SET may begin with independently ordered strings. Reopen each
    table and retain its own nonpath rows, path position and debugger operand. -/
def mipsModePublication (input out text : ByteArray) (tag : Nat) : Except String Unit := do
  let v ← ClassView.view input
  let w ← ClassView.view out
  let before ← v.dynamicStrings input
  let after ← w.dynamicStrings out
  let one := fun (rows : Array (Nat × ByteArray)) =>
    (rows.filter (fun r => ClassView.pathTag r.1)).map Prod.snd == #[text]
  let old ← v.mipsRoles input false
  let fresh ← w.mipsRoles out false
  ClassView.need (one before && old.all (fun (_,rs) => rs.all (fun (_,rows) => one rows)))
    "expected one original MIPS path spelling"
  ClassView.need (after == ClassView.setPathRefs tag none before && fresh == old.map (fun (page,rs) =>
    (page,rs.map (fun (debug,rows) => (debug,ClassView.setPathRefs tag none rows))))) "published MIPS path mode differs"

def publishedMipsRoles (a : FlagArgs) (opts : Options) (input out : ByteArray)
    (action : Option (Array (Nat × ByteArray) → Array (Nat × ByteArray))) : Except String Unit := do
  if let .error why := ClassView.retainMipsRoles input out action then
    if a.ordinaryPathSet && ClassView.linuxMips32 input then
      if let some text := a.pathValue "--set-rpath" then
        if (mipsModePublication input out text (if opts.forceRpath then 15 else 29)).isOk then return
    throw why

def publishPathFile (a : FlagArgs) (opts : Options) (path : System.FilePath)
    (input out : ByteArray) (roleGoal : Option (List (Array (Nat × ByteArray))) := none) : IO Unit := do
  let published := Id.run do
    unless a.ordinaryPathSet do return out
    if let some placed := ClassView.lowerExecHeaders input out (opts.pageSize.getD 4096) then
      if (validateBytes placed).isOk && (ClassView.retainRuntimeRelocations out placed).isOk then
        if let .ok groups := ClassView.roleNotes out then
          if ((ClassView.NoteFrame.byUse groups).check placed).isOk then return placed
    return out
  let removal := (a.has "--remove-rpath" || (a.bytesValue "--remove-needed").isSome) &&
    !(a.has "--shrink-rpath") && a.replacements.isEmpty && a.renames.isEmpty &&
    ["--set-rpath","--add-rpath","--set-soname","--add-needed"].all (fun k => (a.bytesValue k).isNone)
  let action := if removal then some (ClassView.keptDynamicStrings (a.byteStrings "--remove-needed")
    (a.has "--remove-rpath")) else none
  IO.ofExcept (publishedMipsRoles a opts input published action)
  publishFlagFile a opts path input published roleGoal
  if input != out && (a.pathValue "--set-rpath").isSome then
    if let some idx := keptUnnamedSymbol? input out then
      IO.eprintln s!"warning: symbol table entry refers to an unnamed section (index {idx}); section reference preserved"

def classFlags (a : FlagArgs) (mips : Bool := false) : Bool :=
  a.replacements.isEmpty && a.renames.isEmpty &&
    a.flags.all (fun s => (mips && s == "--add-debug-tag") || ["--print-interpreter", "--print-os-abi", "--print-soname",
      "--print-rpath", "--print-needed", "--print-execstack", "--clear-execstack",
      "--set-execstack", "--debug", "--no-sort", "--no-clobber-old-sections",
      "--force-rpath", "--no-default-lib"].contains s) &&
    a.values.all (fun (s,_) => ["--set-os-abi", "--set-interpreter", "--page-size",
      "--output", "--allowed-rpath-prefixes", "--clear-symbol-version"].contains s)

def classDynamicFlags (a : FlagArgs) (src : ByteArray) : IO ByteArray := do
  let out ← if a.has "--no-default-lib" then IO.ofExcept (ClassView.setNoDefaultLib src) else pure src
  if a.has "--add-debug-tag" then IO.ofExcept (ClassView.addMipsDebugTag out) else pure out

/-- Realize an OSABI byte assignment when the original file licenses it. -/
def setClassOsAbi (v : ClassView.View) (input : ByteArray) (code : UInt8) : Except String ByteArray := do
  if code == input[7]! then return input
  let cell := ClassView.Span.mk 7 1
  ClassView.need (!v.pht.overlaps cell && !v.sht.overlaps cell && v.exclusive cell)
    "EI_OSABI overlaps another ELF record"
  return input.set! 7 code

/-- Run the common, fixed-extent operations against the class-selected
    interpretation. The on-disk file is published only after all actions. -/
def classActions (a : FlagArgs) (input : ByteArray) : IO ByteArray := do
  let v ← IO.ofExcept (ClassView.view input)
  let mut out := input
  if a.has "--print-interpreter" then
    let s ← IO.ofExcept (v.section out ".interp")
    printInterpreterSection (s.file.bytes out)
  if a.has "--print-os-abi" then IO.println (flagAbiName (OsAbi.ofByte out[7]!))
  if let some name := a.value "--set-os-abi" then
    let abi ← flagAbi name
    out ← IO.ofExcept (setClassOsAbi v out abi.encode)
  let dynamic := a.has "--print-soname" && v.objType == 3
  let refs ← if dynamic then IO.ofExcept (v.dynamicStrings out) else pure #[]
  let strings := fun (tag : Nat) => refs.toList.filterMap fun (kind,s) =>
    if kind == tag then some s else none
  if a.has "--print-soname" && v.objType == 3 then
    if let some s := (strings 14).getLast? then
      unless s.isEmpty do flagLine s
  if let some text := a.bytesValue "--set-interpreter" then
    unless text.isEmpty do out ← IO.ofExcept (v.setInterpreter out text)
  if a.has "--print-rpath" then printPathBytes out
  if a.has "--print-execstack" then
    IO.println ("execstack: " ++ match v.stack with
      | some p => if p.flags % 2 == 1 then "X" else "-"
      | none => "?")
  else if a.has "--clear-execstack" || a.has "--set-execstack" then
    out ← IO.ofExcept (v.placeStack out (!a.has "--clear-execstack") ((a.value "--page-size").bind String.toNat?))
  if a.has "--print-needed" then
    printNeededLines v out
  out ← IO.ofExcept (ClassView.PathVersionPlacement.clearVersions out (a.byteStrings "--clear-symbol-version"))
  out ← classDynamicFlags a out
  let _ ← IO.ofExcept (ClassView.view out)
  return out

def replaceForeignNeeded (a : FlagArgs) (src : ByteArray) : IO ByteArray :=
  if a.replacements.isEmpty then pure src
  else IO.ofExcept (NeededReplacement.foreignReplaceWithSpelling src a.replacements ((a.value "--page-size").bind String.toNat? |>.getD 4096))

/-- Preserve upstream's dependency-then-loader-flag order after a class-aware path edit. -/
def foreignPathFlags (a : FlagArgs) (src : ByteArray) : IO ByteArray := do
  if a.has "--print-needed" then printNeededLines (← IO.ofExcept (ClassView.view src)) src
  let out ← replaceForeignNeeded a src
  classDynamicFlags a out

/-- Append complete dependency operands after the preceding string reservation. -/
def reserveNeededNames (seed : ByteArray) (names : List ByteArray) : ByteArray :=
  names.foldl (fun bytes name => bytes ++ name.push 0) seed

/-- Reserve the following NEEDED spellings in the pool already being grown for a
    missing path. The embedded terminator keeps the requested path unchanged. -/
def pathWithNeededStorage (input path : ByteArray) (names : List ByteArray)
    (force : Bool) (page : Nat) (keep : Bool) : Except String ByteArray := do
  unless path.isEmpty do
    let reserve := reserveNeededNames (path.push 0) (ClassView.nameSet names)
    if let .ok middle := ClassView.insertPath input reserve force none page keep then return middle
  ClassView.setClassPath input path force none page keep

/-- Choose a publication from the supplied candidate and an optional additional
    source realization. A candidate which passes the original cache query retains priority. -/
def cachePublication (src out : ByteArray) (alternative : Unit → Except String ByteArray) : Except String ByteArray := do
  unless (src[4]? == some 1 || src[5]? == some 2) && src != out do return out
  let _ ← (StoredNeeded.noRuntimeCache src.size).run src
  match (StoredNeeded.noRuntimeCache out.size).run out with
  | .ok _ => return out
  | .error reason =>
    let .ok other := alternative () | throw reason
    let .ok _ := (StoredNeeded.noRuntimeCache other.size).run other | throw reason
    return other

def replacementAlternative (a : FlagArgs) (input : ByteArray) (_ : Unit) : Except String ByteArray := do
  unless !a.replacements.isEmpty && (a.bytesValue "--remove-needed").isNone &&
      (a.bytesValue "--add-needed").isNone && !a.has "--remove-rpath" do throw "no alternative"
  let some source ← MappedRequirements.elect input | throw "no elected replacement"
  let original ← StoredNeeded.interpret input
  NeededReplacement.originalSpelling input a.replacements source original

/-- The path and dependency stages can each change the mapped NOTE context. -/
def publishPathOrNeeded (a : FlagArgs) (opts : Options) (path : System.FilePath)
    (input out : ByteArray) (roleGoal : Option (List (Array (Nat × ByteArray))) := none)
    (alternative : Unit → Except String ByteArray := fun _ => .error "") : IO Unit := do
  let out ← IO.ofExcept (cachePublication input out alternative)
  if a.editsSearchPath then IO.ofExcept (ClassView.retainRuntimeRelocations input out)
  if !a.replacements.isEmpty then IO.ofExcept (NeededReplacement.retainForeignOperands input out)
  publishPathFile a opts path input out roleGoal

/-- A bare DT_DEBUG insertion into a complete physical row array with neither a
    DT_DEBUG nor a DT_NULL would place the new terminator in the one appended row.
    Shifting that row as well overruns the enlarged array by one record. -/
def debugShiftOverrun (a : FlagArgs) (input : ByteArray) : Bool := Id.run do
  unless a.flags == ["--add-debug-tag"] && a.values.all (·.1 == "--output") &&
      a.replacements.isEmpty && a.renames.isEmpty do return false
  let .ok v := ClassView.view input | return false
  let .ok dyn := v.section input ".dynamic" | return false
  let span := dyn.file
  let stride := v.format.dynamic.size
  unless span.pos % v.format.word == 0 && span.len % stride == 0 &&
      span.len + stride < 2^32 do return false
  let .ok rows := v.format.rows input span false | return false
  return rows.size * stride == span.len && !rows.any (·.1 == 21)

/-- Both string-dependent fields use their elected owner. All remaining
validity and placement predicates read the actual unchanged file. -/
def storedPathNative (input : ByteArray) : Bool :=
  match ClassView.StoredRunpath.read input with
  | .error _ => false
  | .ok (r,_) => (validateBytesAtPools input r.head.dyn.link r.sym.link).isOk

/-- Only the existing source-licensed stored constructor and its actual
reader identity may use validation independent of the `.dynstr` name. -/
def storedPathValid (input out text : ByteArray) : Bool := Id.run do
  unless storedPathNative input do return false
  if out == input then return ClassView.StoredRunpath.samePath input text
  let .ok v := ClassView.view input | return false
  unless (ClassView.StoredRunpath.setWithCapacity v input text).toOption == some out do return false
  return storedPathNative out

/-- A page-selected field can lie in a nominal hole. Preserve the complete original
file when its certified assignments reproduce the entire computed body. -/
def framedPathFile? (input body : ByteArray) (bodySize : Nat) (e : ElfFile)
    (text : ByteArray) (force : Bool) : Option ByteArray := do
  let v ← (Adapter.ofElfFile e).toOption
  let #[row] := (e.dynamic.getD #[]).filter (·.isRpathish) | none
  let (_,some slot) ← exclusiveSlotAt? input e v row none (some text) | none
  guard (text.size ≤ slot.stop)
  let out ← (slot.convert (if force then 15 else 29)).toOption
  guard (out.extract 0 bodySize == body)
  return out

/-- A mode-only request can keep the complete input or retag its existing path fields. -/
def storedMode? (src path : ByteArray) (e : ElfFile) (force : Bool) : Option ByteArray := do
  guard (!path.isEmpty && !path.data.contains 0)
  let some roles ← (ClassView.pathNameSource src).toOption | none
  if let .ok fixed := ClassView.MappedPathSet.check src roles path force src then return fixed
  guard ((FileTrailer.split src e).body == src)
  guard ((ResolutionCache.cacheOwner src e).toOption == some none &&
    (roles.view.runtimeCacheNotes src).toOption.any List.isEmpty && (pathProgramReads src e).isEmpty)
  let fitted : Except String ByteArray := do
    let .bytes b ← (replaceMultiplePathsBytes {forceRpath := force} src e path).mapError reprStr
      | throw "missing ordinary byte candidate"
    return b
  let out ← (ClassView.MappedPathSet.chooseSet src (some roles) path force fitted).toOption
  guard ((validateBytes out).isOk)
  (PathOccurrences.check src roles path force out).toOption

def ordinaryPathInput (a : FlagArgs) (input : ByteArray) : IO ParsedElf := do
  let pe ← IO.ofExcept <| (parse input).mapError fun err =>
    match err with
    | .dynamicMissingNull =>
      if debugShiftOverrun a input then
        "DYNAMIC section has no DT_NULL terminator (upstream DT_DEBUG insertion diagnostic: setSubstr: write extends past end of section)"
      else parseErrorMessage err
    | other => parseErrorMessage other
  IO.ofExcept (commandSectionNames pe.elf)
  if pe.elf.header.objType != 2 && pe.elf.header.objType != 3 then
    throw <| IO.userError "wrong ELF type"
  return pe

def restorePathOutput (a : FlagArgs) (opts : Options) (input : ByteArray)
    (e : ElfFile) (parts : FileTrailer.Input) (body : ByteArray) : IO ByteArray := do
  if body == input then return input
  let restored ← IO.ofExcept (FileTrailer.restore input e parts body)
  if restored.size > body.size+(input.size-parts.body.size) then do
    if let some text := a.pathValue "--set-rpath" then
      let original ← if let some abi := a.value "--set-os-abi" then
        pure (input.set! 7 (← flagAbi abi).encode) else pure input
      pure ((framedPathFile? original body parts.body.size e text opts.forceRpath).getD restored)
    else pure restored
    else pure restored

def ordinaryPathBody (a : FlagArgs) (opts : Options) (input : ByteArray)
    (ordinaryPath : Bool) (pe : ParsedElf) : IO ByteArray := do
  let retained := if a.has "--no-clobber-old-sections" then some [] else none
  let parts := FileTrailer.split input pe.elf
  let (_, result) ← (flagRunActions a opts ordinaryPath).run ⟨ProgramEditSource.ofInput parts.body pe, retained, none⟩
  let out ← restorePathOutput a opts input pe.elf parts result.bytes
  let out ← if ordinaryPath then do
    let raw := (a.pathValue "--set-rpath").getD {}
    if raw.data.contains 0 then pure out else
      match ← IO.ofExcept (ClassView.pathNameSource input) with
      | some roles => pure <| if PathOccurrences.multiple roles then out else
          (ClassView.MappedPathSet.cleanup input roles out).toOption.getD out
      | none => pure out
    else pure out
  if !a.renames.isEmpty && a.has "--remove-rpath" && !a.has "--shrink-rpath" && result.bytes != out then
    IO.ofExcept ((← IO.ofExcept (removalEvidence result.bytes)).check result.bytes out)
  if let some expected := result.notes then
    IO.ofExcept (expected.check out)
  if out != input then
    if let .error e := validateBytes out then throw <| IO.userError s!"validate: {e.message}"
  return out

def ordinaryPathOutput (a : FlagArgs) (opts : Options) (input : ByteArray)
    (ordinaryPath : Bool := false) : IO ByteArray := do
  ordinaryPathBody a opts input ordinaryPath (← ordinaryPathInput a input)

/-- Prefer a checked mode-only edit, then try the ordinary writer with its existing repair. -/
def preferredPathOutput (a : FlagArgs) (opts : Options) (input : ByteArray) : IO ByteArray := do
  let pe ← ordinaryPathInput a input
  let path := (a.pathValue "--set-rpath").getD {}
  if !a.has "--no-clobber-old-sections" then
    if let some out := storedMode? input path pe.elf opts.forceRpath then
      return ← restorePathOutput a opts input pe.elf (FileTrailer.split input pe.elf) out
  let out ← ordinaryPathBody a opts input true pe
  match ← IO.ofExcept (ClassView.pathNameSource input) with
  | some source => IO.ofExcept (PathOccurrences.checkOrRepair input source path opts.forceRpath out)
  | none => pure out

/-- Project the path setter and its publication arguments after recognizing both setters.
    Prefix filtering is consumed only by SHRINK. Its flag still excludes this branch. -/
def FlagArgs.groupedSetArgs (a : FlagArgs) : FlagArgs :=
  {a with values := a.values.filter (fun kv => kv.1 != "--set-os-abi" && kv.1 != "--allowed-rpath-prefixes")
          flags := a.flags.filter (!["--print-os-abi","--print-rpath"].contains ·)}

/-- Declared object values in this file's elected i386 page image. -/
def i386PathObjects (src : ByteArray) : Except String (List ClassView.ObjectValue) := do
  let v ← ClassView.view src
  let some layers := v.i386Pages src | throw "missing i386 object mapping"
  ClassView.objectValues v src layers (← ClassView.objectLocations v src)

/-- Resolve the linked and two mapped i386 tables independently, retaining their
    ordered library, configuration, filter and audit names across the ABI write. -/
def i386RetainedNames (src : ByteArray) : Except String (List ClassView.PathStrings) := do
  let v ← ClassView.view src
  let some layers := v.i386Pages src | throw "missing i386 string mapping"
  let read := fun pool rows => ClassView.PathStrings.withoutPaths <$> ClassView.pathRoleStrings pool rows
  let dyn ← v.section src ".dynamic"
  let linked ← if dyn.kind == 8 then pure #[] else do
    let some pool := v.sections[dyn.link]? | throw "missing linked string table"
    read (pool.file.bytes src) (← v.format.rows src dyn.file)
  let mapped ← (← v.i386ProgramRoles src layers).mapM fun origin => do
    let (rows,_,pool) ← v.mappedStringTable src layers origin
    read pool rows
  return linked :: mapped

/-- Apply the two requests in upstream order. Each original table keeps its own
    dependency order. Check the emitted cache-adjusted image before the sole write. -/
def classOsAbiPath (isI386 : Bool) (a pathArgs : FlagArgs) (opts : Options) (path : System.FilePath)
    (input text : ByteArray) (abiName : String) : IO Unit := do
  let before ← IO.ofExcept (ClassView.view input)
  if a.has "--print-os-abi" then IO.println (flagAbiName (OsAbi.ofByte input[7]!))
  let code := (← flagAbi abiName).encode
  let staged ← IO.ofExcept (setClassOsAbi before input code)
  if a.has "--print-rpath" then printPathBytes staged
  let tag := if opts.forceRpath then 15 else 29
  let name := InterpSection.visible text
  let candidate ← IO.ofExcept (ClassView.setClassPath staged text opts.forceRpath none
    (opts.pageSize.getD 4096) (a.has "--no-clobber-old-sections"))
  let out ← IO.ofExcept do
    let out ← cachePublication input candidate (fun _ => .error "")
    ClassView.need (out[7]? == some code) "path changes the requested OS ABI"
    if isI386 then
      ClassView.need ((← i386PathObjects input) == (← i386PathObjects out))
        "OS ABI and path edit changes an i386 object value"
      ClassView.retainRuntimeRelocations input out
      ClassView.need ((← i386RetainedNames input) == (← i386RetainedNames out))
        "published dynamic strings differ from their role requests"
      return out
    let after ← ClassView.view out
    let linked ← before.dynamicStrings input
    let original ← before.mipsRoles input false
    let one := fun (rs : Array (Nat × ByteArray)) => rs.countP (ClassView.pathTag ·.1) == 1
    ClassView.need (one linked && original.all (fun (_,rs) => rs.all (fun (_,refs) => one refs)))
      "expected one path per MIPS dynamic table"
    ClassView.need ((← after.dynamicStrings out) == ClassView.setPathRefs tag (some name) linked)
      "OS ABI and path edit changes the linked MIPS names"
    let final ← after.mipsRoles out false
    let target := original.map fun (page,roles) =>
      (page,roles.map fun (debug,refs) => (debug,ClassView.setPathRefs tag (some name) refs))
    ClassView.need (target == final) "OS ABI and path edit changes mapped MIPS roles"
    ClassView.need ((← ClassView.mipsGrowthVersions input (some (tag,name))) ==
                    (← ClassView.mipsGrowthVersions out none) &&
                    (← ClassView.mipsPathObjects input) == (← ClassView.mipsPathObjects out))
      "OS ABI and path edit changes MIPS versions, names or objects"
    ClassView.retainRuntimeRelocations input out
    return out
  publishFlagFile pathArgs opts path input out

abbrev mipsOsAbiPath := classOsAbiPath false

def flagFile (a : FlagArgs) (opts : Options) (path : System.FilePath) : IO Unit := do
  let input ← IO.FS.readBinFile path
  if a.has "--print-rpath" && a.flags.all (fun k =>
      ["--print-rpath","--debug","--no-sort","--force-rpath","--no-clobber-old-sections"].contains k) &&
      a.values.all (fun (k,_) => ["--output","--page-size","--allowed-rpath-prefixes"].contains k) && a.replacements.isEmpty && a.renames.isEmpty then
    printPathBytes input
    return ← publishFlagFile a opts path input input
  let foreign := input[4]? == some 1 || input[5]? == some 2
  if input[4]? == some 1 then
    if let (some abi, some text) := (a.value "--set-os-abi", a.pathValue "--set-rpath") then
      let pathArgs := a.groupedSetArgs
      let format := ClassView.Format.mk false (input[5]? == some 2)
      let machine := format.field input format.header 0 .machine
      if pathArgs.ordinaryPathSet && (machine == 8 || (machine == 3 && input[5]? == some 1)) then
        return ← classOsAbiPath (machine == 3) a pathArgs opts path input text abi
  let a ← if foreign && a.has "--print-interpreter" && (a.bytesValue "--set-interpreter").isSome then do
    let v ← IO.ofExcept (ClassView.view input)
    printInterpreterSection ((← IO.ofExcept (v.section input ".interp")).file.bytes input)
    pure {a with flags := a.flags.filter (· != "--print-interpreter")}
  else pure a
  if !foreign && a.ordinaryPathSet then
    let preferred ← try
      pure (some (← preferredPathOutput a opts input))
    catch _ => pure none
    if let some out := preferred then
      return ← publishPathOrNeeded a opts path input out
  -- Numeric AArch64 roots remain usable when the linked string table is
  -- renamed. Keep normal parsing, final validation, cache and relocation gates.
  if a.has "--remove-rpath" && a.replacements.isEmpty && a.renames.isEmpty &&
      a.flags.all (fun k => ["--remove-rpath","--print-rpath","--debug","--no-sort","--no-clobber-old-sections"].contains k) &&
      a.values.all (fun (k,_) => k == "--output") then
    let candidate := do (← removalEvidence input).choose input (ClassView.StoredRunpath.removePreferred input)
    if let .ok out := candidate then
      let ordinary := (parse input).toOption.any fun parsed =>
        (ResolutionCache.cacheOwner input parsed.elf).toOption == some none && (validateBytes out).isOk
      if ordinary || (storedPathNative input && storedPathNative out &&
          ((StoredNeeded.noRuntimeCache input.size).run input).isOk) then
        if a.has "--print-rpath" then printPathBytes input
        return ← publishPathOrNeeded a opts path input out
  if foreign && (a.bytesValue "--set-soname").isSome && a.renames.isEmpty &&
      a.flags.all (fun key => ["--debug","--no-sort","--no-clobber-old-sections",
        "--force-rpath","--print-soname","--print-rpath","--print-needed","--remove-rpath"].contains key) &&
      a.values.all (fun (key,_) => ["--set-soname","--set-rpath","--set-interpreter","--add-needed","--remove-needed",
        "--output","--page-size"].contains key) then
    let v ← IO.ofExcept (ClassView.view input)
    if a.has "--print-soname" && v.objType == 3 then
      let refs ← IO.ofExcept (v.dynamicStrings input)
      if let some name := ClassView.sonameMeaning refs then
        unless name.isEmpty do flagLine name
    let refs ← if v.objType == 3 || (a.pathValue "--set-rpath").isSome then
      IO.ofExcept (v.dynamicStrings input) else pure #[]
    let pathReserve := if !a.has "--remove-rpath" && !refs.any (fun r => r.1 == 15 || r.1 == 29) then
      (a.pathValue "--set-rpath").filter (!·.isEmpty) |>.map (·.push 0) |>.getD {} else {}
    let sourceNames ← if a.replacements.isEmpty then pure [] else do
      let (owners,_) ← IO.ofExcept (StoredNeeded.interpret input)
      pure (owners.flatMap fun owner => [owner.2.1,owner.2.2])
    let neededReserve := a.replacements.foldl (fun bytes (old,name) =>
      if old != name && sourceNames.contains old then bytes ++ name.push 0 else bytes) pathReserve
    let additions := ClassView.nameSet (a.byteStrings "--add-needed")
    let reserve := reserveNeededNames neededReserve additions
    let named ← IO.ofExcept (ClassView.setClassSoname input
      ((a.bytesValue "--set-soname").getD {}) (opts.pageSize.getD 4096)
      (a.has "--no-clobber-old-sections") reserve)
    let named ← if let some ip := a.bytesValue "--set-interpreter" then
      if ip.isEmpty then pure named
      else IO.ofExcept ((← IO.ofExcept (ClassView.view named)).setInterpreter named ip)
      else pure named
    if a.has "--print-rpath" then printPathBytes named
    let out ← if let some requested := if a.has "--remove-rpath" then none else a.pathValue "--set-rpath" then
      let source := named
      let sv ← IO.ofExcept (ClassView.view source)
      let stored := if !refs.any (fun r => r.1 == 15 || r.1 == 29) && !requested.isEmpty then
        ClassView.storedStringRow sv source requested
          (if opts.forceRpath then 15 else 29)
        else .error "use path command"
      match stored with
      | .ok out =>
        let before ← IO.ofExcept ((← IO.ofExcept (ClassView.view source)).stringRoles source)
        let after ← IO.ofExcept ((← IO.ofExcept (ClassView.view out)).stringRoles out)
        unless after == before.map (fun rows => #[(if opts.forceRpath then 15 else 29,requested)] ++ rows) do
          throw <| IO.userError "joint SONAME/path role readback differs"
        pure out
      | .error _ => IO.ofExcept (ClassView.setClassPath source requested opts.forceRpath
          none (opts.pageSize.getD 4096) (a.has "--no-clobber-old-sections"))
      else pure named
    if a.has "--print-needed" then printNeededLines (← IO.ofExcept (ClassView.view out)) out
    let removed ← if (a.bytesValue "--remove-needed").isSome || a.has "--remove-rpath" then
      IO.ofExcept (ClassView.removeDynamicStringsBytes out (a.byteStrings "--remove-needed") (a.has "--remove-rpath"))
      else pure out
    let replaced ← replaceForeignNeeded a removed
    let mut final := replaced
    for name in additions.reverse do
      let visible := (StringTable.findNullFrom name 0 0).getD name
      let fv ← IO.ofExcept (ClassView.view final)
      match ClassView.storedStringRow fv final visible 1 true with
      | .ok out =>
        let before ← IO.ofExcept (fv.stringRoles final)
        let after ← IO.ofExcept ((← IO.ofExcept (ClassView.view out)).stringRoles out)
        unless after == before.map (fun rows => #[(1,visible)] ++ rows) do
          throw <| IO.userError "joint SONAME/NEEDED role readback differs"
        final := out
      | .error _ => final ← IO.ofExcept (ClassView.addDynamicNeededBytes final [name]
          (opts.pageSize.getD 4096) (a.has "--no-clobber-old-sections"))
    return ← publishPathOrNeeded a opts path input final
  if foreign && a.renames.isEmpty &&
      a.flags.all (fun k => ["--debug","--no-sort","--no-clobber-old-sections","--remove-rpath",
        "--print-needed","--print-rpath"].contains k) &&
      a.values.all (fun (k,_) => ["--add-needed","--remove-needed","--output","--page-size"].contains k) &&
      (!a.replacements.isEmpty || (a.bytesValue "--add-needed").isSome || (a.bytesValue "--remove-needed").isSome || a.has "--remove-rpath") then
    if a.has "--print-needed" || a.has "--print-rpath" then
      let v ← IO.ofExcept (ClassView.view input)
      if a.has "--print-rpath" then printPathBytes input
      if a.has "--print-needed" then
        printNeededLines v input
    let libs := a.byteStrings "--remove-needed"
    let paths := a.has "--remove-rpath"
    let removed ← if ClassView.linuxMips32 input && a.replacements.isEmpty && (a.bytesValue "--add-needed").isNone &&
        (!libs.isEmpty || paths) then IO.ofExcept (ClassView.removeMipsOrPrimary input libs paths)
      else if a.replacements.isEmpty || (a.bytesValue "--remove-needed").isSome || a.has "--remove-rpath" then
      IO.ofExcept (ClassView.removeDynamicStringsBytes input libs paths)
      else pure input
    let replaced ← replaceForeignNeeded a removed
    let out ← IO.ofExcept (ClassView.addDynamicNeededBytes replaced (a.byteStrings "--add-needed")
      (opts.pageSize.getD 4096) (a.has "--no-clobber-old-sections"))
    return ← publishPathOrNeeded a opts path input out none (replacementAlternative a input)
  -- These controls have no further target writes. The selected realization
  -- preserves every unrelated header and observes all file-backed payloads.
  if let some requested := a.bytesValue "--set-interpreter" then
    if a.interpreterOnly then
      if let .ok v := ClassView.view input then
        if let some bytes ← IO.ofExcept (v.rebindInterpreter? input requested) then
          if !foreign && bytes != input then
            let target ← IO.ofExcept <| (parse bytes).mapError reprStr
            if let .error e := validateElfFile target.elf (preservedEmptySegments := true) then
              throw <| IO.userError s!"validate: {e.message}"
          return ← publishFlagFile a opts path input bytes
        if foreign && v.segments.any (fun p => p.kind == 3 && p.file.len ≤ requested.size) then
          if let .ok bytes := ClassView.growInterpreter v input requested (opts.pageSize.getD 4096)
              (a.has "--no-clobber-old-sections") then return ← publishFlagFile a opts path input bytes
  let addAfterSet := foreign && (a.pathValue "--set-rpath").isSome && (a.bytesValue "--add-needed").isSome &&
    a.replacements.isEmpty && a.renames.isEmpty &&
    a.flags.all (fun k => ["--debug","--force-rpath","--no-sort","--no-clobber-old-sections",
      "--print-rpath","--print-needed"].contains k) &&
    a.values.all (fun (k,_) => ["--set-rpath","--add-needed","--output","--page-size"].contains k)
  if addAfterSet || (a.replacements.isEmpty || foreign) && a.renames.isEmpty &&
      a.flags.all (fun key => (ClassView.linuxMips32 input && key == "--add-debug-tag") || (foreign && ["--no-default-lib","--print-rpath","--print-needed"].contains key) || ["--debug","--force-rpath","--no-sort","--no-clobber-old-sections",
        "--shrink-rpath"].contains key) &&
      a.values.all (fun (key,_) => (foreign && key == "--add-rpath") || ["--set-rpath","--set-interpreter","--output","--page-size",
        "--allowed-rpath-prefixes"].contains key) then
    let printedPath := foreign && a.has "--print-rpath" &&
      ((a.pathValue "--set-rpath").isSome || (a.pathValue "--add-rpath").isSome || a.has "--shrink-rpath")
    let pathInput ← if printedPath then
      if let some ip := a.bytesValue "--set-interpreter" then
        if ip.isEmpty then pure input
        else IO.ofExcept ((← IO.ofExcept (ClassView.view input)).setInterpreter input ip)
      else pure input
      else pure input
    if printedPath then printPathBytes pathInput
    let stageInterpreter := if printedPath then none else a.bytesValue "--set-interpreter"
    let mut request := a.pathValue "--set-rpath"
    if foreign && (a.has "--shrink-rpath" || (a.pathValue "--add-rpath").isSome) then
      let v ← IO.ofExcept (ClassView.view pathInput)
      if a.has "--shrink-rpath" then
        if (v.i386Pages pathInput).isSome then
          let before ← IO.ofExcept (v.stringRoles pathInput)
          let prefixes := a.shrinkPrefixes
          let goals ← ShrinkPath.roleRequests before prefixes (Reader.readU16 pathInput 18)
          let tag := if opts.forceRpath then 15 else 29
          let expected := before.zipWith (fun rows goal => ClassView.setPathRefs tag goal rows) goals
          let source ← match stageInterpreter with
            | some ip => if ip.isEmpty then pure pathInput else IO.ofExcept (v.setInterpreter pathInput ip)
            | none => pure pathInput
          if goals.all Option.isNone && (v.section pathInput ".note.nixos.ldcache").isOk then
            throw <| IO.userError "cache invalidation required"
          let edited ← if expected == before then pure source else do
            if let some first := goals.head?.join.filter fun text => goals.all (· == some text) then
              IO.ofExcept (ClassView.setClassPath source first opts.forceRpath none
                (opts.pageSize.getD 4096) (a.has "--no-clobber-old-sections"))
            else
              let fresh ← IO.ofExcept (ClassView.view source)
              let some freshLayers := fresh.i386Pages source | throw <| IO.userError "missing i386 path mapping"
              IO.ofExcept (ClassView.assignRolePaths fresh source goals opts.forceRpath freshLayers)
          let finalGoal := expected.map fun rows => rows.map fun (k,val) =>
            (k,if k == 1 then (a.replacements.reverse.lookup val).getD val else val)
          return ← publishPathOrNeeded a opts path input (← foreignPathFlags a edited) (some finalGoal)
      let refs ← IO.ofExcept (v.dynamicStrings pathInput)
      let last := fun (tag : Nat) => (refs.filter (fun (k,_) => k == tag)).back?.map Prod.snd
      let old := (last 29).orElse (fun _ => last 15)
      if !a.has "--shrink-rpath" then
        request := (a.pathValue "--add-rpath").map (appendPathComponent (old.getD {}))
      else if let some old := old then
        let libs := refs.toList.filterMap fun (k,s) => if k == 1 then some s else none
        -- The C++ comparison interprets both e_machine words in the source
        -- byte order. Comparing the same raw little-endian view of both words
        -- gives this equality even when the two EI_DATA values differ.
        request := some (← ShrinkPath.shrink old libs (Reader.readU16 pathInput 18)
          a.shrinkPrefixes)
      else
        if (v.section pathInput ".note.nixos.ldcache").isOk then
          throw <| IO.userError "cache invalidation required"
        let ip := (stageInterpreter).getD ByteArray.empty
        let out ← if ip.isEmpty then pure pathInput else IO.ofExcept (v.setInterpreter pathInput ip)
        return ← publishPathOrNeeded a opts path input (← foreignPathFlags a out)
    if let some requested := request then
      if foreign || !a.has "--shrink-rpath" then
        let stored := if addAfterSet then
          (ClassView.storedPathAddition pathInput requested (a.byteStrings "--add-needed") opts.forceRpath).toOption
          else none
        let result := do
          if let some (middle,_) := stored then return middle
          let write := fun (page : Option Nat) => ClassView.setClassPath pathInput requested opts.forceRpath
            stageInterpreter (page.getD 4096) (a.has "--no-clobber-old-sections")
          if addAfterSet then
            pathWithNeededStorage pathInput requested (a.byteStrings "--add-needed")
              opts.forceRpath (opts.pageSize.getD 4096) (a.has "--no-clobber-old-sections")
          else if foreign || stageInterpreter.isSome then
            match write opts.pageSize with
            | .ok out => return out
            | .error why =>
              let some ip := stageInterpreter | throw why
              let remaining := {a with
                flags := a.flags.filter (· != "--force-rpath")
                values := a.values.filter (·.1 != "--set-rpath")}
              unless ClassView.linuxMips32 pathInput && remaining.interpreterOnly do throw why
              let page := opts.pageSize.getD 4096
              let keep := a.has "--no-clobber-old-sections"
              let middle ← ClassView.growInterpreter (← ClassView.view pathInput) pathInput ip page keep
              let out ← ClassView.setClassPath middle requested opts.forceRpath none page keep
              let final ← ClassView.view out
              let interp := (← final.section out ".interp").file
              ClassView.need ((final.segments.find? (fun (p : ClassView.Segment) => p.kind == 3)).any (fun (p : ClassView.Segment) => p.file == interp) &&
                interp.bytes out == ip.push 0) "grouped edit changes the counted interpreter"
              ClassView.retainMipsRoles pathInput out (some (ClassView.setPathRefs
                (if opts.forceRpath then 15 else 29) (some (InterpSection.visible requested))))
              ClassView.need ((← ClassView.mipsPathVersions pathInput) == (← ClassView.mipsPathVersions out) &&
                (← ClassView.mipsPathObjects pathInput) == (← ClassView.mipsPathObjects out))
                "grouped edit changes MIPS version or object meaning"
              return out
          else
            (← PathOccurrences.evidence pathInput requested opts.forceRpath).place pathInput requested opts.forceRpath opts.pageSize write
        match result with
        | .ok out =>
          let accepted := foreign ||
            ((((parse pathInput).isOk && (validateBytes out).isOk) ||
              (!opts.forceRpath && (stageInterpreter).isNone && storedPathValid pathInput out requested)) &&
              (out == pathInput || (ClassView.view pathInput >>= (·.runtimeCacheNotes pathInput)).toOption.any List.isEmpty))
          if accepted then
            Patchelf.Log.debug "using class-indexed DYNAMIC path realization"
            if addAfterSet then
              let v ← IO.ofExcept (ClassView.view out)
              let mid ← IO.ofExcept (v.stringRoles out)
              let before ← IO.ofExcept ((← IO.ofExcept (ClassView.view input)).stringRoles input)
              IO.ofExcept (ClassView.checkPathRoleRequest before mid
                (some (if opts.forceRpath then 15 else 29, requested)) [])
              if a.has "--print-needed" then printNeededLines v out
              let names := a.byteStrings "--add-needed"
              let final ← match stored with
                | some (_,final) => pure final
                | none => IO.ofExcept (ClassView.addDynamicNeededBytes out names (opts.pageSize.getD 4096)
                    (a.has "--no-clobber-old-sections"))
              return ← publishPathOrNeeded a opts path input final (some (mid.map (ClassView.addedDynamicStrings names)))
            return ← publishPathOrNeeded a opts path input (← foreignPathFlags a out)
        | .error why => if foreign then throw <| IO.userError why
  let fixedOnly := (a.bytesValue "--set-interpreter").isNone && !a.has "--set-execstack" && !a.has "--clear-execstack"
  if classFlags a (ClassView.linuxMips32 input) && (foreign || (fixedOnly && !a.has "--no-default-lib")) then
    let onlyNeeded := a.has "--print-needed" &&
      a.flags.all (fun key => key == "--print-needed" || key == "--debug") &&
      a.values.all (fun (key,_) => key == "--output")
    if !foreign && !onlyNeeded then
      let _ ← IO.ofExcept <| (parse input).mapError parseErrorMessage
    let out ← classActions a input
    if !foreign && out != input then
      if let .error e := validateBytes out then throw <| IO.userError s!"validate: {e.message}"
    return ← publishFlagFile a opts path input out
  let out ← ordinaryPathOutput a opts input
  publishPathFile a opts path input out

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

def runFlags (args : List String) (process : Bool := false) : IO UInt32 := do
  try
    if args.isEmpty then IO.eprint flagHelp; return (1 : UInt32)
    match ← parseFlagArgs args {} process with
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
