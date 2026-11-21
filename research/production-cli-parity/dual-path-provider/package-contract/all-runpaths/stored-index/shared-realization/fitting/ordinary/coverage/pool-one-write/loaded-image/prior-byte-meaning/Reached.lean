import Materialize
open Patchelf.Elf.ClassView FastOrigin

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "SOURCE")
  let src ← IO.FS.readBinFile file
  let v ← IO.ofExcept (view src)
  let os ← IO.ofExcept (objectLocationsAt true v src (256^v.format.word) false)
  let result ← IO.ofExcept <| v.worldValues src .both fun _ ls origins => do
    let mut read := 0
    let mut direct := 0
    let mut largest := 0
    for obj in os do
      let s := obj.memory
      if s.len > 4096 then continue
      let p ← objectPayload v src ls s
      let q ← meaning src ls s
      need (p == q) "payload bytes disagree"
      read := read+1
      largest := max largest s.len
      if (v.runtimeOrigin (some ls) src s.pos s.len).isOk then direct := direct+1
    return (origins,read,direct,largest)
  IO.println (repr result)
