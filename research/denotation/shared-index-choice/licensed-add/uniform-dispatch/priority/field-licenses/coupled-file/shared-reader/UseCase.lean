import ReaderEquivalence
open Patchelf Elf ClassView
def summary (r : Except String (Option PathNameSource)) : String :=
  match r with
  | .error e => "error " ++ e
  | .ok none => "ineligible"
  | .ok (some s) => s!"ok linked={s.linked.size}, world-role counts={s.worlds.map (·.2.length)}"
def main (names : List String) : IO Unit := do
  for path in names do
    let src ← IO.FS.readBinFile path
    for (tag,use) in [("linux",ProgramTableUse.linuxMain),("glibc",.glibcOpened),("both",.both)] do
      let old := summary (ReaderComparator.previous use src)
      let new := summary (pathNameSourceFor use src)
      unless old == new do throw (IO.userError "changed result")
      IO.println s!"{(System.FilePath.mk path).fileName} {tag} {new}"
