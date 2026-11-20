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

def main (args : List String) : IO UInt32 := do
  if let head :: _ := args then
    if !head.startsWith "-" && cmdRoot.applyExtensions.subCmds.any (·.meta.name == head) then
      return ← cmdRoot.validate (← args.mapM resolveArg)
  runFlags args (process := true)
