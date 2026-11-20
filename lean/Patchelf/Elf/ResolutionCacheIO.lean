/- Filesystem-dependent construction of the persistent NixOS loader note. -/
module

public import Patchelf.Elf.ResolutionCache

@[expose] public section

namespace Patchelf.Elf.ResolutionCache

/-- POSIX access(2), as used by upstream; false includes every access error. -/
@[extern "patchelf_posix_access"] opaque access (path : @& String) (mode : UInt32) : IO Bool

def needsSearchHint (dir : String) : IO Bool := do
  if dir.isEmpty || !dir.startsWith "/" || dir.contains '$' then return true
  if !(← (System.FilePath.mk dir).isDir) || !(← access dir 1) then return true
  return ← access (dir ++ "/glibc-hwcaps") 0

/-- Keep every occurrence and run-path position, including duplicates. The
    upstream map sorts keys but does not stop after the first exact match. -/
def resolveDescriptor (needed runPath : List String) : IO ByteArray := do
  let mut rows : List (String × String) := []
  for dir in runPath do
    let hint ← needsSearchHint dir
    for lib in needed do
      if lib.contains '/' then continue
      let path := dir ++ "/" ++ lib
      if hint || (← access path 4) then
        let value := if hint then "?" ++ dir else "=" ++ path
        match rows.lookup lib with
        | none => rows := rows ++ [(lib, value)]
        | some old => rows := rows.map fun (key, entry) =>
            (key, if key == lib then old ++ ":" ++ value else entry)
  let sortedRows := rows.mergeSort (fun a b => a.1 ≤ b.1)
  if sortedRows.isEmpty then return ByteArray.empty
  return sortedRows.foldl (fun bytes (lib, paths) =>
    bytes ++ lib.toUTF8 ++ zeros 1 ++ paths.toUTF8 ++ zeros 1) ByteArray.empty ++ zeros 1

/-- Return output bytes and any upstream no-cache warning. Existing notes are
    compared by descriptor, and a stale or unreadable note fails without write.
    The pure constructor's finite placement profile remains explicit. -/
def build (input : ByteArray) (e : ElfFile) (pageSize : Nat) : IO (Except String (ByteArray × Option String)) := do
  try
    let existing ← IO.ofExcept (cacheOwner input e)
    let stale := "--build-resolution-cache: a resolution cache note is already present; rebuild from an unpatched binary"
    let skip (reason : String) : Except String (ByteArray × Option String) :=
      if existing.isSome then .error stale else .ok (input, some ("warning: --build-resolution-cache: " ++ reason ++ "; no cache written"))
    let some dynamicIdx := e.findIdxByName ".dynamic".toUTF8
      | return skip "no dynamic section (statically linked?)"
    let some stringsIdx := e.findIdxByName ".dynstr".toUTF8
      | return skip "no dynamic section (statically linked?)"
    if e.dynamicIdx != some dynamicIdx || e.dynstrIdx != some stringsIdx then
      return .error "cache construction requires the named dynamic/string sections to match the production reader"
    let some dynamic := e.dynamic | return .error "dynamic section is not decoded"
    let some strings := e.dynstr | return .error "dynamic string section is not decoded"
    let mut needed := []
    let mut runpath : Option String := none
    let mut rpath : Option String := none
    for entry in dynamic do
      if entry.tag == DynTag.null then break
      if entry.tag == DynTag.needed || entry.tag == DynTag.runpath || entry.tag == DynTag.rpath then
        let some bytes := strings.lookup entry.value.toNat | return .error "cache string offset out of bounds"
        let some text := String.fromUTF8? bytes | return .error "cache construction requires UTF-8 dependency/path strings"
        if entry.tag == DynTag.needed then needed := needed ++ [text]
        else if entry.tag == DynTag.runpath then runpath := some text
        else rpath := some text
    let path := runpath.orElse (fun _ => rpath) |>.getD ""
    let components := if path.isEmpty then [] else path.splitOn ":"
    if needed.isEmpty || components.isEmpty then
      return skip "no DT_NEEDED entries or run path to resolve"
    let desc ← resolveDescriptor needed components
    if desc.isEmpty then return skip "no libraries resolved against the run path"
    if let some (_, span?) := existing then
      let stored := match span? with
        | some span => some (input.extract span.pos (span.pos + span.len))
        | none => descriptor input e
      if stored == some desc then return .ok (input, none)
      else return .error stale
    return (construct input e desc pageSize).map (fun output => (output, none))
  catch err => return .error err.toString

end Patchelf.Elf.ResolutionCache
