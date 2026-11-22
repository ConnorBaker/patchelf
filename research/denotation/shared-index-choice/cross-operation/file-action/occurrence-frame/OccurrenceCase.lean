import ObjectReadFrame
open Patchelf.Elf ClassView StoredNeeded
private def ids : List ObjectId := [(25,47),(25,50)]
private def schedule (src : ByteArray) (wanted : Nat) : Except String Words := do
  let (((f,sites),_),_) ← (requirements src.size).run src
  let pairs := [("libboth.so".toUTF8,"libboth.so:x".toUTF8),("libother.so".toUTF8,"libother.so:x".toUTF8)]
  let assignments ← sites.mapM fun s => do
    let prior ← decode f s (s.word.bytes src)
    return (prior,if prior=action pairs prior then s.word.bytes src else encode f s.word.len wanted)
  return writes sites assignments

private def check (src : ByteArray) (ws : Words) (admit same : Bool) (linked : List Nat) : IO Unit := do
  let old ← IO.ofExcept (packageObjectReads src ids)
  let out := emit src ws
  let fresh ← IO.ofExcept (packageObjectReads out ids)
  let m := fresh.meaning out
  let bytes := linked.map fun n => ByteArray.mk #[n.toUInt8]
  let expected := (bytes.map some, [65536,32768,16384,8192,4096].map fun p => (p,[bytes,bytes]))
  let outcome := PackageWatch.fromOriginal src ws ids
  unless m == expected && (m == old.meaning src) == same && outcome.isOk == admit do
    throw (IO.userError s!"unexpected qualification={outcome.isOk} fresh={repr m}")
  IO.println s!"{repr (outcome.map (fun _ => ()))} linked={repr linked} mapped=5x2"

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected a GNU watch file")
  let src ← IO.FS.readBinFile file
  let f ← IO.ofExcept (identify src)
  let positive ← IO.ofExcept (schedule src 456)
  let bad ← IO.ofExcept (schedule src 224)
  check src positive true true [200,200]
  check src bad false false [200,224]
  let change (field value : Nat) : Words := [(⟨field,8⟩,encode f 8 value)]
  check src (positive ++ change 66808 130513) false false [200,1]
  check src (positive ++ change 66808 130720) false true [200,200]
  let fresh := emit src positive
  if fresh == src || fresh != src.set! 64977 1 then throw (IO.userError "wrong normal offered bytes")
