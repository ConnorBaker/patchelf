import AcquiredValues
import SelectedObjects
import ImportCommand
import AddTrial
open Patchelf Elf CLI ClassView
private def status : Except String α → String
  | .ok _ => "ok"
  | .error e => e

def main (xs : List String) : IO Unit := do
  for x in xs do
    let src ← IO.FS.readBinFile x
    let raw := "libfoo.so".toUTF8
    for compact in [true,false] do
      match AddTrial.prepareLayout src raw 4096 compact with
      | .error e => IO.println s!"{x} {compact} plan {e}"
      | .ok q =>
        let old := I386Object.acquire src q.image q.frame q.world
        let obj := I386Object.selected src q.image q.frame q.world
        let imp := ImportPlacement.atPrepared src raw q.image q.rows q.frame q.world q.active
        let real := (do let a ← i386Imports src; checkI386Imports a q.image.out)
        let actual := (do let a ← i386PathObjects src; let b ← i386PathObjects q.image.out; pure (a==b) : Except String Bool)
        IO.println s!"{x} {compact} {q.image.out.size} old={status old} obj={status obj} imp={status imp} freshObject={repr actual} freshImports={status real}"
