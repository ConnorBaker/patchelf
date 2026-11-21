import BothGuards
import Publish
import CacheChain
import Patchelf.CLI.Flags
open Patchelf Elf ClassView StoredNeeded
private def run (b : ByteArray) (name : String) := do
 let names := [name.toUTF8]
 let v ← view b
 let p ← cacheErasure b
 let dep ← planNeededRemoval b names false
 let stage := emit b dep.words
 let final := p.val.output stage
 let actual ← removeMipsOrPrimary b names false
 let worlds ← phtWorlds v (fun i => v.format.field b v.format.program (v.phBase i)) .both
 let mut checked := 0
 let mut errors := []
 for (_,layers,origins) in worlds do
  for o in origins do
   let (_,rows) ← v.mappedDynamic b layers o
   let (_,pool) ← v.mappedPool b layers rows
   match CacheRemoval.requirements v b p.val dep.words layers pool rows with
   | .ok _ => checked := checked+1
   | .error e => errors := e::errors
 let args : Patchelf.CLI.FlagArgs := {values := [("--remove-needed",.inl name)]}
 let action := some (keptDynamicStrings names false)
 let published := Patchelf.CLI.publishedMipsRoles args {} b final action
 let retained := retainCacheRemovalRoles b final
 let predicted := (CacheRemoval.publication b (p.val.words ++ dep.words) names).map (fun _ => ())
 let joint := (CacheRemoval.both b names).map (fun out => Subtype.val out==final)
 return (joint,predicted, actual==stage,checked,errors.eraseDups,published,retained)
def main (args : List String) : IO Unit := do
 for file in args do
  let b ← IO.FS.readBinFile file
  for name in ["libfoo.so","libc.so.6"] do
   IO.println s!"{file} {name} {repr (run b name)}"
