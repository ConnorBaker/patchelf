import Candidate
open Patchelf.Elf.ClassView

deriving instance Repr for LoadPages
deriving instance Repr for PathNameRole
deriving instance Repr for PathNameSource

def inspect (x : Except String (Option PathNameSource)) : String :=
  match x with
  | .error e => "error " ++ e
  | .ok none => "unrecognized"
  | .ok (some s) => reprStr (s.symbols.map Array.size, s.linked.map (fun r => (r.strings.size,r.extent.len)),
      s.worlds.map fun (p,rs) => (p, rs.map fun (r : PathNameRole) => (r.phtOrigin,r.symbols.map Array.size)))

def main (args : List String) : IO Unit := do
  for name in args do
    let b ← IO.FS.readBinFile name
    for (label,mode) in [("linux", ProgramTableUse.linuxMain), ("glibc",.glibcOpened), ("both",.both)] do
      let before := pathNameSourceFor mode b
      let after := factoredPathNameSourceFor mode b
      let detail := reprStr before
      unless detail == reprStr after do throw (IO.userError s!"{name} {label}: {inspect before} != {inspect after}")
      IO.println (reprStr (name,label,detail))
      IO.eprintln (reprStr (name,label,inspect before))
