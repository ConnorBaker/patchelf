import Action
open Patchelf Patchelf.Elf ClassView

def check (path : String) (raw : String) (force : Bool) : IO Unit := do
 let src ← IO.FS.readBinFile path
 let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing source")
 let m ← IO.ofExcept (Patchelf.CLI.PathOccurrences.goal src s raw.toUTF8 force)
 let expected : PathStrings := if path.endsWith "p0m0.so" then #[(29,some raw.toUTF8)] else
  let original := if path.endsWith "multi-15.so" then 15 else 29
  let first := if original == 15 && !force && raw.toUTF8.size > "$ORIGIN/old".toUTF8.size then raw.toUTF8 else "libconsumer.so".toUTF8
  #[(original,some first),(if force then 15 else 29,some raw.toUTF8)]
 let all := m.linked.toList ++ m.worlds.flatMap (fun (_,rs) => rs)
 unless !all.isEmpty && all.all (fun rs => MappedPathSet.paths rs == expected) do
  throw (IO.userError "actual goal path order/text differs")
 for rs in m.linked do
  IO.println s!"{path} {raw} force={force}: {repr ((MappedPathSet.paths rs).map fun (t,b) => (t,b.map String.fromUTF8!))}"
 unless m.symbols == s.meaning.symbols do throw (IO.userError "goal changed symbols")

def main : IO Unit := do
 for t in [15,29] do
  for force in [false,true] do
   check s!"multi-{t}.so" "/s" force
   check s!"multi-{t}.so" "/a/much/longer/request" force
 check "fixtures/p0m0.so" "/new" false
