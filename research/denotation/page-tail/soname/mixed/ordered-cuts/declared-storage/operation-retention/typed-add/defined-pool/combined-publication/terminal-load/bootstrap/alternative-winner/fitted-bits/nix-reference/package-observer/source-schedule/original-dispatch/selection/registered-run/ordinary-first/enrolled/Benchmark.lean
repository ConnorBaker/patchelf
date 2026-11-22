import Meaning
open Patchelf Elf CLI
def main (xs : List String) : IO UInt32 := do
  let [file,dest,text,n] := xs | return 2
  let argv := ["--set-rpath",text,"--output",dest,file]
  for i in [:n.toNat!+1] do
    for use in (if i % 2 == 0 then [false,true] else [true,false]) do
      let begin ← IO.monoNanosNow
      let status ← runFlags argv true (fun _ => if use then [PackageSet.observe text.toUTF8] else []) (fun _ => some (fun _ _ _ _ => some none))
      let stop ← IO.monoNanosNow
      if status != 0 then return status
      if i > 0 then IO.println s!"{use} {stop-begin}"
  return 0
