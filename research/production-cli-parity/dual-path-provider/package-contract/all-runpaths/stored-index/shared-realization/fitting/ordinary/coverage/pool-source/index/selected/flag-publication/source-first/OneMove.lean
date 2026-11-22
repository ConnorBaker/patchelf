import Patchelf.CLI.Flags
open Patchelf Elf CLI

/-- A single selected production mover call. A miss returns control to the caller. -/
def firstMove (a : FlagArgs) (opts : Options) (src : ByteArray) (pe : ParsedElf) := do
  let raw ← movablePath? a opts src
  let result ← movedPublication? a opts src pe.elf raw
  result.toOption

def main (argv : List String) : IO Unit := do
  if let ["--original",file,text] := argv then
    let src ← IO.FS.readBinFile file
    let some s ← IO.ofExcept (ClassView.pathNameSource src) | throw (IO.userError "no original roles")
    let raw := text.toUTF8
    let same := ClassView.MappedPathSet.normalize s.meaning == ClassView.MappedPathSet.setMeaning s.meaning raw true
    let fixed := (ClassView.MappedPathSet.check src s raw true src).toOption.any (· == src)
    IO.println s!"normalized identity={same} actual unchanged check={fixed} multiple={PathOccurrences.multiple s}"
    return
  let [file, text, dest] := argv | throw (IO.userError "source, operand, destination")
  let src ← IO.FS.readBinFile file
  let a : FlagArgs := {flags:=["--force-rpath"],values:=[("--output",.inl dest),
    ("--set-rpath",.inr text.toUTF8)], files:=#[file]}
  let opts : Options := {forceRpath:=true,outputPath:=some ⟨dest⟩}
  let pe ← ordinaryPathInput a src
  match firstMove a opts src pe with
  | some result =>
    IO.println s!"move emits {result.1.size}, equal input={result.1 == src}, warning source equals output={result.2.any (· == result.1)}"
    commitPrepared a opts ⟨file⟩ src result
  | none => IO.println "move declined"
