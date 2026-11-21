import Patchelf.Main
open Patchelf Elf ClassView CLI
def accept (input candidate : ByteArray) : Except String Unit := do
  let before ← ClassView.view input
  let code : UInt8 := 3
  let tag := 29
  let name := "/nonexistent".toUTF8
  let out ← cachePublication input candidate (fun _ => .error "")
  ClassView.need (out[7]? == some code) "path changes the requested OS ABI"
  let after ← ClassView.view out
  let linked ← before.dynamicStrings input
  let original ← before.mipsRoles input false
  let one := fun (rs : Array (Nat × ByteArray)) => rs.countP (ClassView.pathTag ·.1) == 1
  ClassView.need (one linked && original.all (fun (_,rs) => rs.all (fun (_,refs) => one refs)))
    "expected one path per MIPS dynamic table"
  ClassView.need ((← after.dynamicStrings out) == ClassView.setPathRefs tag (some name) linked)
    "OS ABI and path edit changes the linked MIPS names"
  let final ← after.mipsRoles out false
  let target := original.map fun (page,roles) =>
    (page,roles.map fun (debug,refs) => (debug,ClassView.setPathRefs tag (some name) refs))
  ClassView.need (target == final) "OS ABI and path edit changes mapped MIPS roles"
  ClassView.need ((← ClassView.mipsGrowthVersions input (some (tag,name))) ==
                  (← ClassView.mipsGrowthVersions out none) &&
                  (← ClassView.mipsPathObjects input) == (← ClassView.mipsPathObjects out))
    "OS ABI and path edit changes MIPS versions, names or objects"
  ClassView.retainRuntimeRelocations input out
  return ()

def keys (v : View) (src : ByteArray) : Except String (List (Nat × Nat × Option (Nat × Nat) × Nat × Nat)) := do
 let objects ← objectLocations v src
 return objects.map fun (o : ObjectLocation) => (o.table,o.symbol,(o.file.map fun f => (f.pos,f.len)),o.memory.pos,o.memory.len)

def checkPairs : IO Unit := do
 let some dir ← IO.getEnv "OWNER_PROBE" | throw (IO.userError "missing source directory")
 let src ← IO.FS.readBinFile (dir++"/before")
 let code ← _root_.main ["--output",dir++"/actual","--set-os-abi","linux","--set-rpath","/nonexistent",dir++"/before"]
 if code != 0 then throw (IO.userError s!"grouped SET {code}")
 for name in ["actual","swapped","different","rename"] do
  let variant ← IO.FS.readBinFile (dir++"/"++name)
  let real ← IO.FS.readBinFile (dir++"/actual")
  let out := if name == "actual" then real else (variant.set! 7 real[7]!).set! 556 real[556]!
  let checked := accept src out
  let v ← IO.ofExcept (view src)
  let w ← IO.ofExcept (view out)
  let old ← IO.ofExcept (mipsPathObjects src)
  let new ← IO.ofExcept (mipsPathObjects out)
  let loc ← IO.ofExcept (keys v src)
  let cur ← IO.ofExcept (keys w out)
  IO.println s!"{name}: matches={old==new}, locations={loc==cur}, pages={old.map Prod.fst}, objects={old.head!.2.length}, abi={out[7]?}, mode={out[556]?}, exactFinalChecks={repr checked}"
#eval checkPairs
