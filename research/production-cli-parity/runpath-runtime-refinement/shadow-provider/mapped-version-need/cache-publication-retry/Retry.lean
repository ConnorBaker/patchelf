import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.CLI

def main : IO Unit := do
  let load := fun (key : String) => IO.FS.readBinFile (System.FilePath.mk key)
  let src ← load "ordinary"
  let named ← load "cached"
  let mapped ← load "mapped"
  let short ← load "short"
  let args : FlagArgs := {
    values := [("--output", .inl "result")]
    replacements := [("libchoice.so".toUTF8, "other.so".toUTF8)] }
  let actual := replacementAlternative args src
  let safe ← IO.ofExcept (actual ())
  let namedAfter ← load "named-after"
  let exact := fun (input first : ByteArray) (next : Unit → Except String ByteArray) =>
    (cachePublication input first next).map fun b =>
      if b == safe then "requested" else if b == input then "source" else if b == first then "first" else "other"
  let missing := fun (_ : Unit) => Except.error (α := ByteArray) "alternative unavailable"
  for (key,check) in [
    ("actual alternative on injected named edited target",exact src namedAfter actual),
    ("named first, missing alternative",exact src namedAfter missing),
    ("named first, mapped-note alternative",exact src namedAfter fun _ => .ok mapped),
    ("short first, named alternative",exact src short fun _ => .ok named),
    ("cached source, safe alternative",exact named safe fun _ => .ok safe),
    ("equal cached input, missing alternative",exact named named missing),
    ("safe first, unsafe alternative",exact src safe fun _ => .ok named),
    ("empty replacement alternative",exact src namedAfter (replacementAlternative {} src)),
    ("extra removal alternative",exact src namedAfter (replacementAlternative
      {args with values := ("--remove-needed",.inl "x")::args.values} src)),
    ("extra addition alternative",exact src namedAfter (replacementAlternative
      {args with values := ("--add-needed",.inl "x")::args.values} src)),
    ("extra path removal alternative",exact src namedAfter (replacementAlternative
      {args with flags := ["--remove-rpath"]} src))] do
    IO.println (repr (key,check))
  IO.FS.writeBinFile "sparse-result" safe
  let sentinel := "existing destination".toUTF8
  for (key,next) in [("published-rescue",actual),("published-first-error",missing),
      ("published-unsafe",fun _ => Except.ok mapped)] do
    IO.FS.writeBinFile "result" sentinel
    let status ← try
      publishPathOrNeeded args { outputPath := some "result" } "ordinary" src namedAfter none next
      pure "ok"
    catch e => pure ("error " ++ e.toString)
    let bytes ← load "result"
    IO.println (repr (key,status,if bytes == safe then "requested" else if bytes == sentinel then "sentinel" else "other"))
