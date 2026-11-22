import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView MappedPathSet Encoder

private def placedAt (e : ElfFile) (i offset : Nat) :=
  {e with sections := e.sections.modify i fun row => {row with offset := ⟨offset⟩}}

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "source")
  let src ← IO.FS.readBinFile file
  let .ok pe := parse src | throw (IO.userError "source parse")
  let .ok (some s) := pathNameSource src | throw (IO.userError "source roles")
  let some d := pe.elf.dynamicIdx | throw (IO.userError "source DYNAMIC")
  let some hdr := s.view.sections[d]? | throw (IO.userError "wire DYNAMIC")
  let .ok ps := objectProtectionAt src s (pure [hdr.file]) | throw (IO.userError "source protections")
  let _ :: _ := ps | throw (IO.userError "missing source objects")
  let start := hdr.file.pos
  for (name,plan) in [("existing",pe.elf),("moved",placedAt pe.elf d (start+16)),
       ("header-conflict",placedAt pe.elf d (pe.elf.header.shoff.val-160)),
       ("section-conflict",placedAt pe.elf (d-1) (start+160))] do
    match encodePathStorage src s plan d ps with
    | .error why => IO.println s!"{name} refuses {why}"
    | .ok wire =>
      let some row := (Decode.decodeShdrs wire plan.header.shoff.val plan.header.shnum.toNat)[d]? |
        throw (IO.userError "missing emitted descriptor")
      IO.println s!"{name} accepts {row.size.val} {repr (wire[row.offset.val+160]?)}"
