import Patchelf.CLI.Flags
open Patchelf Elf ClassView MappedPathSet CLI

def main (args : List String) : IO Unit := do
  let [input, operand, dest] := args | throw (IO.userError "source text output")
  let src ← IO.FS.readBinFile input
  let raw := operand.toUTF8
  let pe ← IO.ofExcept ((parse src).mapError reprStr)
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing source role")
  let some bytes := storedMode? src raw pe.elf true | throw (IO.userError "failed expected stored mode")
  IO.FS.writeBinFile dest bytes
  let junk := ByteArray.mk #[255]
  let missing := chooseSet src none raw true (.ok junk) (some (fun _ => .error "callback"))
  unless missing.toOption == some junk do throw (IO.userError "absent-role caller")
  if bytes != src then
    let .error first := finish src s raw true src | throw (IO.userError "expected original refusal")
    for cb in [(fun _ => .ok junk), (fun _ => .error "callback")] do
      let .error e := finish src s raw true src (some cb) | throw (IO.userError "unverified repair was accepted")
      unless e == first do throw (IO.userError "lost first error")
    let repaired ← IO.ofExcept (finish src s raw true src (some fun _ => .ok bytes))
    unless repaired == bytes do throw (IO.userError "changed accepted repair")
    IO.println s!"missing role returns junk; two bad repairs retain '{first}'; checked repair returns {bytes.size}"
