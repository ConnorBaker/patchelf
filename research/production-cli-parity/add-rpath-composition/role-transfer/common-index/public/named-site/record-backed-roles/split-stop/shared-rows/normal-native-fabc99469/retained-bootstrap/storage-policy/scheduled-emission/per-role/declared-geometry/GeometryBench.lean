import PrefixValidity
import ProjectionOnce
import TypedFile
open Patchelf Elf CLI ClassView StoredNeeded EarlierRoot PrefixAdd
structure Sample where
  src : ByteArray
  text : ByteArray
  old : ParsedElf
  q : Offer src text
  m : Model q
  valid : m.elf.IsValid
  raw : ByteArray
private def run (mode : Nat) (s : Sample) : Bool :=
  if mode=0 then (s.m.geometry s.old).isOk else if mode=1 then (s.m.once s.valid).isOk
  else (validateBytes s.raw).isOk

def main (args : List String) : IO Unit := do
  let n :: files := args | throw (IO.userError "rounds and fixture paths")
  let rounds := n.toNat!.max 1
  let mut sample := #[]
  for i in files do
    let src ← IO.FS.readBinFile i
    let request := if i == "elected1" then "$ORIGIN/plugins" else "$ORIGIN/../lib"
    let o ← IO.ofExcept (PrefixAdd.original src request.toUTF8 "unused-output" i)
    let m ← IO.ofExcept (typed o.q)
    let ⟨n⟩ ← IO.ofExcept (namedFile o m)
    sample := sample.push ⟨src,o.text,o.parsed,o.q,m,n.isValid,emit src o.q.ws⟩
  for modes in [[0,1,2],[2,0,1],[1,2,0]] do
    for mode in modes do
      let start ← IO.monoNanosNow
      let mut hits := 0
      for i in [:(rounds*sample.size)] do
        if let some s := sample[i%sample.size]? then
          if run mode s then hits := hits+1
      let finish ← IO.monoNanosNow
      IO.println s!"{mode} {rounds*sample.size} {hits} {finish-start}"
