import Patchelf.CLI.Flags
import Patchelf.Elf.ProgramReadRole

open Patchelf Elf CLI ClassView MappedPathSet BootstrapPrefix
def main (args : List String) : IO Unit := do
  let [original,offered] := args | throw (IO.userError "original candidate")
  let src ← IO.FS.readBinFile original
  let bytes ← IO.FS.readBinFile offered
  let a : FlagArgs := {values := [("--output",.inl "out"),("--add-rpath",.inr "x".toUTF8)],files := #[original]}
  let e := (← IO.ofExcept ((parse src).mapError parseErrorMessage)).elf
  let some (s,_) := coupledAdd? a src | throw (IO.userError "uncoupled original")
  let some (.uniform goal) := addPathRequest? a src e | throw (IO.userError "original request")
  let some text := goal.pathValue "--set-rpath" | throw (IO.userError "missing path")
  let pe ← IO.ofExcept ((parse bytes).mapError parseErrorMessage)
  let some p := pe.elf.phdrs.find? (·.type == Layout.PhType.PT_DYNAMIC) | throw (IO.userError "missing dynamic")
  let some r := pe.elf.dynamic | throw (IO.userError "missing section")
  let some index := pe.elf.dynstrIdx | throw (IO.userError "missing named pool")
  IO.println (repr ((validateBytes bytes).isOk,(validateBytesAtPools bytes index index).isOk,(parseLoadable bytes).isOk,
    (commandSectionNames pe.elf).isOk, (requirePathPool bytes pe.elf).isOk, programReadRole bytes pe.elf p == .dynamic,
    p.offset.val,p.filesz.val,p.memsz.val,bytes.size,r.size*Layout.dynEntrySize))
  IO.println (repr (checkAppendReady src bytes e s (fun _ => text) text, (retainRuntimeRelocations src bytes).isOk))
