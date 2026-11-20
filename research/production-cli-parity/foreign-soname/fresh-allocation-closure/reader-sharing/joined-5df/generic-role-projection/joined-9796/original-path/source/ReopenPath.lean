import PathSequenceRecords
open Patchelf.Elf.ClassView.StoredRunpath

def main (args : List String) : IO Unit := do
  let [src,mid,fin] := args | throw (IO.userError "source middle removed")
  let (refs,names) ← IO.ofExcept (observe (← IO.FS.readBinFile src))
  let after ← IO.ofExcept (observe (← IO.FS.readBinFile mid))
  let restored ← IO.ofExcept (observe (← IO.FS.readBinFile fin))
  unless after == (refs.push (29,"libc.so.6".toUTF8),names) && restored == (refs,names) do
    throw (IO.userError "ordered path or retained symbol names disagree")
  IO.println s!"originalRefs={refs.size} targetRefs={after.1.size} symbolNames={names.size} namedSymbols={(names.filter Option.isSome).size} allNamesEqual=true"
