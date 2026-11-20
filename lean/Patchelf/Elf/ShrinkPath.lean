module

public import Patchelf.Elf.Reader

@[expose] public section
namespace Patchelf.Elf.ShrinkPath

/-- Upstream keeps each empty component before a colon and drops the trailing empty component. -/
def components (path : ByteArray) : List ByteArray := Id.run do
  let mut parts := #[]
  let mut start := 0
  for i in [:path.size] do
    if path[i]! == 58 then
      parts := parts.push (path.extract start i)
      start := i + 1
  if start < path.size then parts := parts.push (path.extract start path.size)
  return parts.toList

/-- The resolver is called in component and outstanding NEEDED occurrence order.
    An empty component probes the root directory. Relative components are kept literally. -/
def select [Monad m] (probe : ByteArray → m Bool) (dirs prefixes needed : List ByteArray) : m ByteArray := do
  let mut pending := needed
  let mut result := ByteArray.empty
  for dir in dirs do
    let relative := !dir.isEmpty && dir[0]? != some 47
    let mut keep := relative
    if !relative && (prefixes.isEmpty || prefixes.any (fun p => dir.extract 0 p.size == p)) then
      let directory := dir.push 47
      let rest ← pending.filterM fun name => return !(← probe (directory ++ name))
      keep := rest.length < pending.length
      pending := rest
    if keep then result := if result.isEmpty then dir else result.push 58 ++ dir
  return result

/-- POSIX path bytes are explicitly NUL-terminated by the caller. This narrow
    bridge reads at most one Elf32_Ehdr when the pathname is not UTF-8. -/
@[extern "patchelf_posix_read_elf_header"]
opaque readRawHeader (terminated : @& ByteArray) (label : @& String) : IO ByteArray

def libraryMachine (path : ByteArray) : IO (Option UInt16) := do
  try
    let (label, bytes) ← match String.fromUTF8? path with
      | some name => do pure (name, ← (← IO.FS.Handle.mk ⟨name⟩ .read).read 52)
      | none => do
        let label := reprStr path.data
        pure (label, ← readRawHeader (path.push 0) label)
    if bytes.size < 52 then throw <| IO.userError s!"{label}: missing ELF header"
    if Reader.readU32 bytes 0 != 0x464c457f then throw <| IO.userError s!"{label}: not an ELF executable"
    if Reader.readU8 bytes 6 != 1 then throw <| IO.userError s!"{label}: unsupported ELF version"
    let cls := Reader.readU8 bytes 4
    if cls != 1 && cls != 2 then throw <| IO.userError s!"{label}: ELF executable is not 32 or 64 bit"
    return some (Reader.readU16 bytes 18)
  catch
    | .noFileOrDirectory .. => return none
    | err => throw err

def shrink (path : ByteArray) (needed : List ByteArray) (machine : UInt16) (prefixes : List ByteArray) :
    IO ByteArray :=
  select (fun file => return (← libraryMachine file) == some machine) (components path) prefixes needed

end Patchelf.Elf.ShrinkPath
