import ObjectProjection
open Patchelf.Elf ClassView StoredNeeded MappedRequirements NeededReplacement

def report (src : ByteArray) : Except String (List String) := do
  let some s ← elect src | throw "not i386"
  let old := "libchoice.so".toUTF8
  let text := "other.so".toUTF8
  let (w,r) ← spellingMaterials src old text s
  let roots := decide (Licensed src w (MappedElection.support src s.view))
  let table := s.view.sections.zipIdx.toList.all (fun t => decide (SymbolCellsCovered s.view src w t))
  let sparse ← spellBytes src w r
  let publicOut ← foreignReplaceWithSpelling src [(old,text)] 4096
  let some actual ← elect publicOut | throw "missing emitted roles"
  let origins := s.objects.map fun o => ((o.file.map (·.pos)),o.memory.pos,o.memory.len,pageOrigin s.layers o.memory)
  return [s!"{origins}",s!"licensed={decide (Licensed src w r)}",s!"covered={spellingObjectsCovered src s w}",
    s!"roots={roots}",s!"tables={table}",s!"projected={(observedObjects sparse).toOption == some (some s.objectData)}",s!"public=spell {publicOut == sparse}",s!"reopened={s.objectData == actual.objectData}",
    s!"allMeanings={s.meaning [(old,text)] == actual.meaning []}"]

def main (args : List String) : IO Unit := do
  for filename in args do
    let result := report (← IO.FS.readBinFile filename)
    IO.println s!"{filename}: {repr result}"
