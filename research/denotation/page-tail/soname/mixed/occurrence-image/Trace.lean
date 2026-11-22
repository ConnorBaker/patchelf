import Patchelf.CLI.Flags
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
def main (argv : List String) : IO Unit := do
  let [srcFile,stem,wanted,mode,path] := argv | throw (IO.userError "arguments")
  let src ← IO.FS.readBinFile srcFile
  let pe ← IO.ofExcept ((parse src).mapError parseErrorMessage)
  let init : FlagFileState := ⟨ProgramEditSource.ofInput src pe,none,none⟩
  let opts : Options := {forceRpath := mode == "force"}
  let (_, st) ← (setWholeSoname opts init wanted.toUTF8 false).run init
  IO.FS.writeBinFile (stem++".stage") st.bytes
  let e := st.parsed.elf
  let some s ← IO.ofExcept (pathNameSource st.bytes) | throw (IO.userError "source")
  let some rows := e.dynamic | throw (IO.userError "rows")
  let some pool := e.dynstr | throw (IO.userError "pool")
  let v ← IO.ofExcept ((Adapter.ofElfFile e).mapError reprStr)
  let idx := finalTagIndex rows .rpath
  let typed := Adapter.toElfFile e (replacePathAt v opts.forceRpath path.toUTF8 none)
  let own := dynamicRowImage e rows idx ⟨if opts.forceRpath then .rpath else .runpath,pool.bytes.size.toUInt64⟩
    (some (pool.appendPathBytes path.toUTF8).toTable)
  let goal ← IO.ofExcept (PathOccurrences.goal st.bytes s path.toUTF8 opts.forceRpath)
  for (label,image) in [("typed",typed),("occurrence",own)] do
    let bytes ← IO.ofExcept (placedStringPool opts st.bytes e image s)
    let clean ← IO.ofExcept (MappedPathSet.cleanup st.bytes s bytes (moved := true))
    IO.FS.writeBinFile (stem++"."++label) clean
    let some target ← IO.ofExcept (pathNameSource clean) | throw (IO.userError "target")
    IO.println s!"{label} finalGoal={MappedPathSet.normalize target.meaning == goal} checked={(PathOccurrences.check st.bytes s path.toUTF8 opts.forceRpath clean).isOk} worlds={repr (target.worlds.map Prod.fst)}"
