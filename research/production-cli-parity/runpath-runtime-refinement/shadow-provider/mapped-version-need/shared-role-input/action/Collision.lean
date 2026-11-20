import Patchelf.Elf.NeededSpelling
open Patchelf.Elf.MappedRequirements Patchelf.Elf.NeededReplacement Patchelf.Elf.StoredNeeded

def main (args : List String) : IO Unit := do
  let [source] := args | throw <| IO.userError "source"
  let src ← IO.FS.readBinFile source
  let input := fun bytes => do
    let some r ← IO.ofExcept (elect bytes) | throw <| IO.userError "missing runtime source"
    pure r.observe
  let act := fun bytes pairs => IO.ofExcept (foreignReplaceWithSpelling bytes pairs 4096)
  let a := "libchoice.so".toUTF8
  let b := "other.so".toUTF8
  let swap := [(a,b),(b,a)]
  let left := [(a,b)]
  let right := [(b,a)]
  let single ← act src swap
  let mid ← act src left
  let final ← act mid right
  let duplicate ← act src [(a,b),(a,a)]
  let before ← input src
  let simultaneous ← input single
  let sequential ← input final
  let identity ← input duplicate
  unless before.rename (rename swap) == simultaneous && before.rename (rename right ∘ rename left) == sequential &&
      identity == before && simultaneous != sequential do throw <| IO.userError "mismatch"
  let deps := fun (s : Patchelf.Elf.MappedRequirements.Observation) => s.names.map fun os => os.toList.filterMap fun (k,n) =>
    if k == 1 then String.fromUTF8? n else none
  IO.println (repr (deps before,deps simultaneous,deps sequential,deps identity))
