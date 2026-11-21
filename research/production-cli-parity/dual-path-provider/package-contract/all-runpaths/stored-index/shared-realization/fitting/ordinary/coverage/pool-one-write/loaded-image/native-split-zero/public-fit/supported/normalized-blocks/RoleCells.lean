import ObjectPayloadSupport
import Patchelf.Elf.MappedPathSet
open Patchelf Elf ClassView VersionSupport

def main (args : List String) : IO Unit := do
  for name in args do
    let src ← IO.FS.readBinFile name
    let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "no roles")
    for dynamicOnly in [false,true] do
      let os ← IO.ofExcept (objectLocations s.view src)
      let os := os.filter fun o => (s.view.sections[o.table]?.map (·.kind) == some (if dynamicOnly then 11 else 2)) && o.memory.pos == 0x20000 && o.memory.len == 2097152
      let mut files : Array (Nat × Nat) := #[]
      let mut middle : Array UInt8 := #[]
      let mut count := 0
      for (_,roles) in s.worlds do
        for r in roles do
          for o in os do
            for a in (pieces r.layers o.memory).filterMap (cell src.size r.layers) do
              if !files.contains (a.pos,a.len) then files := files.push (a.pos,a.len)
            let (_,m) ← IO.ofExcept (objectPayload s.view src r.layers o.memory)
            let b := (m[256]?.bind (fun b => b[3]?)).getD 0
            if !middle.contains b then middle := middle.push b
            count := count+1
      IO.println s!"{name}: dynsym={dynamicOnly} observations={count} FILE={files} midpoint+3={middle}"
  let [a,b,c,d] := args | throw (IO.userError "expected original4/out4/original3/out3")
  for (x,y) in [(a,b),(c,d),(a,d),(c,b)] do
    let first ← IO.FS.readBinFile x
    let last ← IO.FS.readBinFile y
    let some s ← IO.ofExcept (pathNameSource first) | throw (IO.userError "no original roles")
    let some t ← IO.ofExcept (pathNameSource last) | throw (IO.userError "no final roles")
    let old ← IO.ofExcept (MappedPathSet.initialObjectsAt first s)
    let new ← IO.ofExcept (MappedPathSet.initialObjectsAt last t)
    let result := MappedPathSet.retainObjectValues first last old new
    IO.println s!"{x} -> {y}: {reprStr result}"
