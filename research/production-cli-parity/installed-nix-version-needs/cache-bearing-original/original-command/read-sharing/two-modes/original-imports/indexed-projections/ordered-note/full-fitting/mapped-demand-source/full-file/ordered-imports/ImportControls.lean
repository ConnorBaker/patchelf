import SourceImports
open Patchelf.Elf ClassView StoredNeeded PathVersionNeeds
private def sorted (rs : List (Nat × List Imports)) := rs.map fun (p,xs) =>
  (p,xs.map fun (a : Imports) => a.qsort fun x y => 
    if x.1 != y.1 then x.1 < y.1 else if x.2.1 != y.2.1 then x.2.1 < y.2.1 else x.2.2.1 ≤ y.2.2.1)

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "original ELF")
  let src ← IO.FS.readBinFile path
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing roles")
  for (case,ws) in [("unchanged",[]),("unused-size",[(⟨0x2b8+3*24+16,1⟩,ByteArray.mk #[1])]),
      ("version-high",[(⟨0x9ca+3*2+1,1⟩,ByteArray.mk #[128])]),
      ("swap-relocations",[(⟨0xcd8,24⟩,src.extract (0xcd8+24) (0xcd8+48)),(⟨0xcd8+24,24⟩,src.extract 0xcd8 (0xcd8+24))])] do
    let out := emit src ws
    let some t ← IO.ofExcept (pathNameSource out) | throw (IO.userError "missing emitted roles")
    let seen ← IO.ofExcept (atSource src s)
    let reached ← IO.ofExcept (atSource out t)
    let old ← IO.ofExcept (importsAt src s seen)
    let new ← IO.ofExcept (importsAt out t reached)
    let count := old.foldl (fun a w => a + (w.2.map Array.size).sum) 0
    let same := old == new
    let admitted := if keys : OrderedImports.symbolWorlds s=OrderedImports.symbolWorlds t then (OrderedImports.source src ws s t keys).isOk else false
    let pass := (check src s out t).isOk
    unless seen==reached && count>0 && same==(case=="unused-size" || case=="unchanged") &&
      admitted==(case=="unchanged") && pass==same && (case != "swap-relocations" || sorted old == sorted new) do throw (IO.userError s!"unexpected {case}: {(same,admitted,pass,count)}")
    IO.println s!"{case}: actual ordered uses {count}, equal bindings {same}, version guard {pass}, source rights {admitted}"
