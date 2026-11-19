import Patchelf.Elf.ProgramTablePlacement
import Patchelf.Elf.Parser
open Patchelf.Elf Patchelf.Elf.Layout Patchelf.Elf.ProgramTablePlacement
def main (args : List String) : IO Unit := do
  let .ok parsed := parse (← IO.FS.readBinFile args[0]!) | throw (IO.userError "parse")
  let some template := parsed.elf.phdrs.find? (·.type == PhType.PT_LOAD) | throw (IO.userError "load")
  let load := fun (off size : Nat) (flags : UInt32) => {template with
    offset := ⟨off⟩, vaddr := ⟨off⟩, paddr := ⟨off⟩, filesz := ⟨size⟩, memsz := ⟨size⟩, align := ⟨4096⟩, flags}
  let rows := #[load 0 4096 5,load 65536 2560 5,load 98304 8 4]
  let check (page expectedBound : Nat) (accepted : Bool) := do
    let some (base,bound,flags) := sourceCoordinates rows rows 64 232 (some page)
      | throw (IO.userError "source PHDR uniquely mapped in first LOAD")
    let result := proposeTable rows 280 base bound flags (load 65536 2560 5,1)
    unless bound == expectedBound && result.isSome == accepted do throw (IO.userError "unexpected election")
    IO.println s!"requested={page} elected={bound} candidate={result.map (·.offset.val)}"
  check 4096 4096 true
  check 16384 16384 true
  check 65536 65536 false
