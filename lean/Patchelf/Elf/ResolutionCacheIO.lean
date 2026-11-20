/- Filesystem-dependent construction of the persistent NixOS loader note. -/
module

public import Patchelf.Elf.ResolutionCache
public import Patchelf.Elf.ShrinkPath

@[expose] public section

namespace Patchelf.Elf.ResolutionCache

/-- Upstream's access(2) checks on a NUL-terminated POSIX pathname. A directory
    probe also requires stat(2) to report a directory. -/
@[extern "patchelf_posix_access_bytes"]
opaque accessBytes (terminated : @& ByteArray) (mode : UInt32) (directory : Bool) : IO Bool

def accessible (path : ByteArray) (mode : UInt32) (directory := false) : IO Bool :=
  accessBytes (path.push 0) mode directory

def needsSearchHint (dir : ByteArray) : IO Bool := do
  if dir[0]? != some 47 || dir.data.contains 36 then return true
  if !(← accessible dir 1 true) then return true
  return ← accessible (dir ++ "/glibc-hwcaps".toUTF8) 0

/-- Every NEEDED occurrence contributes in run-path order; descriptor keys use
    the unsigned byte order of upstream's std::map<std::string, ...>. -/
def resolveDescriptor (needed runPath : List ByteArray) : IO ByteArray := do
  let mut rows : List (ByteArray × ByteArray) := []
  for dir in runPath do
    let hint ← needsSearchHint dir
    for lib in needed do
      if lib.data.contains 47 then continue
      let path := dir.push 47 ++ lib
      if hint || (← accessible path 4) then
        let value := if hint then "?".toUTF8 ++ dir else "=".toUTF8 ++ path
        match rows.lookup lib with
        | none => rows := rows ++ [(lib, value)]
        | some old => rows := rows.map fun (key, entry) =>
            (key, if key == lib then old.push 58 ++ value else entry)
  let sortedRows := rows.mergeSort (fun a b => a.1.data ≤ b.1.data)
  if sortedRows.isEmpty then return ByteArray.empty
  return (sortedRows.foldl (fun bytes (lib, paths) =>
    ((bytes ++ lib).push 0 ++ paths).push 0) ByteArray.empty).push 0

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
    let mut runpath : Option ByteArray := none
    let mut rpath : Option ByteArray := none
    for entry in dynamic do
      if entry.tag == DynTag.null then break
      if entry.tag == DynTag.needed || entry.tag == DynTag.runpath || entry.tag == DynTag.rpath then
        let some bytes := strings.lookup entry.value.toNat | return .error "cache string offset out of bounds"
        if entry.tag == DynTag.needed then needed := needed ++ [bytes]
        else if entry.tag == DynTag.runpath then runpath := some bytes
        else rpath := some bytes
    let path := runpath.orElse (fun _ => rpath) |>.getD {}
    let components := ShrinkPath.components path (keepTrailingEmpty := true)
    if needed.isEmpty || components.isEmpty then
      return skip "no DT_NEEDED entries or run path to resolve"
    let desc ← resolveDescriptor needed components
    if desc.isEmpty then return skip "no libraries resolved against the run path"
    if let some (idx, runtime) := existing then
      if let some note := runtime then
        if note.descriptor.bytes input == desc then return .ok (input, none)
        else return .error stale
      return (reactivate input e idx desc).map (fun out => (out, none))
        |>.mapError fun why => s!"{stale} ({why})"
    return (construct input e desc pageSize).map (fun output => (output, none))
  catch err => return .error err.toString

end Patchelf.Elf.ResolutionCache
