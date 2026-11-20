/-
The executable accepts upstream flags and the port's existing subcommands.
Flag mode accumulates requests across argv and reports errors with status 1.
The legacy subcommand interface keeps its per-command validation and exit codes.
-/
module

public import Patchelf.CLI.Flags

@[expose] public section

open Patchelf.CLI

/-- Resolve `@file` argument values: any argument that begins with `@`
    is replaced by the contents of the file at that path (trimmed).
    This historical subcommand convention applies to flags and positional
    arguments. Flag mode resolves only the operands selected by upstream. -/
def resolveArg (s : String) : IO String := do
  if s.startsWith "@" ∧ s.length > 1 then
    let path : String := s.drop 1 |>.toString
    try
      let body ← IO.FS.readFile (System.FilePath.mk path)
      return body.trimAscii.toString
    catch e =>
      throw <| IO.userError s!"reading @{path}: {e}"
  else
    return s

/-- Resolve a legacy argument once. Response files contain trimmed UTF-8 text.
    Keep the original bytes of literal dependency names and of response filenames. -/
def legacyOperand (s : String) (index : Nat) : IO (String × ByteArray) := do
  let bytes ← operandBytes s index true
  if bytes == s.toUTF8 then
    let text ← resolveArg s
    return (text,text.toUTF8)
  if !s.startsWith "@" then return (s,bytes)
  let path := (s.drop 1).toString
  try
    let body ← readArgumentFile ((bytes.extract 1 bytes.size).push 0) path
    let some text := String.fromUTF8? body
      | throw <| IO.userError s!"Tried to read file '{path}' containing non UTF-8 data."
    let text := text.trimAscii.toString
    return (text,text.toUTF8)
  catch e => throw <| IO.userError s!"reading @{path}: {e}"

/-- One character per byte preserves Cli's ASCII option and terminator grammar.
    The same parser therefore elects the old and new byte operands even when
    several arguments have the same lossy UTF-8 spelling. -/
def legacyReplaceBytes (args : List String) : IO UInt32 := do
  let values ← args.zipIdx.mapM fun (s,i) => legacyOperand s (i+1)
  let text := values.map Prod.fst
  let .ok (_,p) := cmdRoot.process text | return ← cmdRoot.validate text
  if p.hasFlag "help" || p.hasFlag "version" then return ← cmdRoot.validate text
  let encoded := values.map fun (_,b) => String.ofList (b.data.toList.map fun v => Char.ofNat v.toNat)
  let .ok (_,q) := cmdRoot.process encoded | throw <| IO.userError "invalid byte-valued dependency arguments"
  let decode := fun (s : String) => ByteArray.mk (s.toList.toArray.map fun c => c.toNat.toUInt8)
  let arg := fun (p : Cli.Parsed) (name : String) => (p.positionalArg! name).as! String
  if decode (arg q "file") != (arg p "file").toUTF8 ||
      (q.flag? "output").map (fun f => decode (f.as! String)) !=
        (p.flag? "output").map (fun f => (f.as! String).toUTF8) then
    throw <| IO.userError "non-UTF-8 input or output filename for replace-needed"
  return ← runReplaceNeededBytes p (decode (arg q "old")) (decode (arg q "new"))

def main (args : List String) : IO UInt32 := do
  if let head :: _ := args then
    if !head.startsWith "-" && cmdRoot.applyExtensions.subCmds.any (·.meta.name == head) then
      if head == "replace-needed" && args.any (·.contains '�') then return ← legacyReplaceBytes args
      return ← cmdRoot.validate (← args.mapM resolveArg)
  runFlags args (process := true)
