import RefuseRetained
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Research
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def main (args : List String) : IO Unit := do
  let [file,requestFile] := args | throw (IO.userError "SOURCE REQUEST_FILE")
  let src ← IO.FS.readBinFile file
  let old := "wm71mgcaygrmf7nh2fhxysdr5d8nd0m3".toUTF8
  for qs in ([[⟨196616,4⟩],[⟨196657,32⟩],[⟨196656,34⟩],[⟨196657,16⟩,⟨196673,16⟩],[]] : List Apps.Request) do
    let r ← IO.ofExcept (Apps.observe src qs)
    IO.println (qs.map (fun q => (q.pos,q.len)),r.length,Apps.hasHash r old,NixReference.query src old)
    match Apps.obstruction src qs old with
    | .error err => IO.println ("source error",err)
    | .ok h => IO.println ("proved impossible",h.isSome)
    match CacheWord.plan src qs none with
    | .ok _ => IO.println "original cache plan accepts"
    | .error err => IO.println ("original cache plan refuses",err)
  let keys : CacheWord.Keys := ⟨old, "zl52kaadq4njc0qbbnpnvb9r15hyj25l".toUTF8⟩
  match WatchedPublication.feasibleDeactivate src "/example" ⟨196657,32⟩ keys 119 with
  | .ok _ => IO.println "unexpected full-hash success"
  | .error err => IO.println ("actual optional caller",err)
  let text ← IO.FS.readFile requestFile
  match WatchedPublication.feasibleDeactivate src text.trimAscii.toString ⟨196616,4⟩ keys 119 with
  | .ok _ => IO.println "actual four-byte optional caller succeeds"
  | .error err => IO.println ("actual four-byte optional caller refuses",err)
