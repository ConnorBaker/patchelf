module

public import Patchelf.Elf.Reader

@[expose] public section
namespace Patchelf.Elf.ShrinkPath

/-- Split nonempty search paths. Cache hints also retain the component after a trailing colon. -/
def components (path : ByteArray) (keepTrailingEmpty := false) : List ByteArray := Id.run do
  let mut parts := #[]
  let mut start := 0
  for i in [:path.size] do
    if path[i]! == 58 then
      parts := parts.push (path.extract start i)
      start := i + 1
  if start < path.size || (keepTrailingEmpty && !path.isEmpty) then parts := parts.push (path.extract start path.size)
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
    bridge reads at most one Elf32_Ehdr and leaves the original bytes intact. -/
@[extern "patchelf_posix_read_elf_header"]
opaque readRawHeader (terminated : @& ByteArray) (label : @& String) : IO ByteArray

def libraryMachine (path : ByteArray) : IO (Option UInt16) := do
  try
    let label := match String.fromUTF8? path with
      | some name => name
      | none => reprStr path.data
    let bytes ← readRawHeader (path.push 0) label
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

/-- Elect the source path and ordered dependencies of one consumer. -/
def selectRole [Monad m] (probe : ByteArray → m Bool) (prefixes : List ByteArray)
    (rows : Array (Nat × ByteArray)) : m (Option ByteArray) := do
  let last := fun tag => (rows.filter (fun (k,_) => k == tag)).back?.map Prod.snd
  let some old := (last 29).orElse (fun _ => last 15) | return none
  let names := rows.toList.filterMap fun (k,s) => if k == 1 then some s else none
  return some (← select probe (components old) prefixes names)

/-- A file is probed on its first encounter across roles. All roles use its same
machine-match result. Non-ENOENT errors propagate before a file is published. -/
def roleRequests (roles : List (Array (Nat × ByteArray))) (prefixes : List ByteArray)
    (machine : UInt16) : IO (List (Option ByteArray)) := do
  let probe := fun file => do
    if let some answer := (← get).lookup file then return answer
    let answer := (← libraryMachine file) == some machine
    modify ((file,answer) :: ·)
    return answer
  (roles.mapM (selectRole (m := StateT (List (ByteArray × Bool)) IO) probe prefixes)).run' []

end Patchelf.Elf.ShrinkPath
