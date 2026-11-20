import Trial
open Patchelf.Elf FunctorTrial

def main (args : List String) : IO Unit := do
  let pairs : List StoredNeeded.Names := [("libchoice.so".toUTF8,"other.so".toUTF8),("VER_1".toUTF8,"BROKEN".toUTF8)]
  for path in args do
    let bs ← IO.FS.readBinFile path
    let some source ← IO.ofExcept (MappedRequirements.elect bs) | throw (IO.userError "no i386 source")
    let same := candidateMeaning source pairs == source.meaning pairs
    let a := candidateCheck (some source) bs pairs
    let b := MappedRequirements.checkElected (some source) bs pairs
    IO.println s!"meaning={same}; checker={(reprStr a == reprStr b)}; roles={source.roles.length}"
    unless same && (reprStr a == reprStr b) do throw (IO.userError "comparison failed")
  let bytes := "VER_1".toUTF8
  let change := StoredNeeded.rename pairs
  let fixed := mapTagged change (14,bytes)
  let changed := mapTagged change (1,bytes)
  let r : VersionReference.Request := ⟨bytes,(bytes,bytes),123,true⟩
  let result := Request.toActual (change <$> Request.ofActual r)
  let ok := fixed == (14,bytes) && changed == (1,"BROKEN".toUTF8) && result.names == r.names &&
    result.provider == "BROKEN".toUTF8 && result.hash == r.hash && result.hidden == r.hidden
  IO.println s!"fixed/subject/version/hash/hidden={ok}"
  unless ok do throw (IO.userError "fixed-field control failed")
