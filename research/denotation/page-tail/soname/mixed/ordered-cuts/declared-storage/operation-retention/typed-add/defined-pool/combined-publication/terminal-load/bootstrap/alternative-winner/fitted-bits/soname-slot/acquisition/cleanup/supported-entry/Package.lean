import Patchelf.CLI.Flags
import Recorded
open Patchelf Elf CLI ClassView EntryObservation
def main (args : List String) : IO UInt32 := do
  let [src,dst,address,profile] := args | return 2
  let va := address.toNat!
  let opened := fun b => do
    let v ← view b
    let (ls,_) ← InitialLoadTail.activation v b .glibcOpened
    readWithOrigin v ls b va 1
  let key := "sdfjjsa4m5m5pddbg7qqd7zymszfpnm3".toUTF8
  let edge : FileConsumer := ⟨"drop libseccomp reference",fun _ => (fun _ => [], fun out => do
    for n in [:out.size] do
      if out[n]? == key[0]? && out.extract n (n+key.size) == key then throw "retained libseccomp reference")⟩
  let cs := if profile=="both" then [FileConsumer.withReads "opened operand" opened,edge] else []
  runFlags ["--set-rpath","$ORIGIN/new","--output",dst,src] false (fun _ => cs)
