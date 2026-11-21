import Patchelf.CLI.Flags
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI

def main (args : List String) : IO Unit := do
  let dir : System.FilePath := args.head!
  let input ← IO.FS.readBinFile (dir / "source")
  for n in args.tail do
    let out ← IO.FS.readBinFile (dir / n)
    let tag := if n.endsWith "-rpath" then 15 else 29
    let goal := "$ORIGIN/libs".toUTF8
    let before ← IO.ofExcept (view input)
    let after ← IO.ofExcept (view out)
    let some old := before.i386Pages input | throw (IO.userError "missing original pages")
    let some fresh := after.i386Pages out | throw (IO.userError "missing emitted pages")
    let read := fun v b layers => do objectValues v b layers (← objectLocations v b)
    let rows ← IO.ofExcept (after.stringRoles out)
    let srcObjects ← IO.ofExcept (read before input old)
    let outObjects ← IO.ofExcept (read after out fresh)
    if srcObjects != outObjects then throw (IO.userError "different object meanings")
    IO.ofExcept <| retainRuntimeRelocations input out
    IO.ofExcept <| checkPathStringRoles input out (some (tag,goal)) []
    let candidate ← IO.ofExcept (cachePublication input out (fun _ => .error "cache fallback"))
    if candidate != out || out[7]? != some 3 then throw (IO.userError "wrong header/cache result")
    let dst := dir / (n ++ ".published")
    let a : FlagArgs := {values := [("--set-rpath",.inr goal),("--output",.inl dst.toString)]}
    publishFlagFile a {outputPath := some dst, forceRpath := tag == 15} (dir / "source") input out
    if (← IO.FS.readBinFile dst) != out then throw (IO.userError "publisher selected different bytes")
    let bss ← IO.ofExcept (after.runtimeBytes (some fresh) out 0x8049658 4)
    let pad ← IO.ofExcept (after.runtimeBytes (some fresh) out 0x8048658 4)
    IO.println s!"{n} roles={rows.length} objects={srcObjects.length} bss={bss.toList} pad={pad.toList}"
