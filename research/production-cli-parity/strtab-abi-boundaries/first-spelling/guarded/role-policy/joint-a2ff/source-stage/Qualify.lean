import OriginalFree
open Patchelf.Elf Patchelf.CLI FirstStage

def main (args : List String) : IO Unit := do
  for file in args do
    let b ← IO.FS.readBinFile file
    let .ok p := parse b | throw <| IO.userError "parse"
    let e := p.elf
    let first := e.dynstr.any (·.bytes.isEmpty) ||
      (e.dynamic.getD #[]).any (fun r => r.tag == .strsz && r.value == 0)
    let firstMeaning := (firstPathMeaning b none).isOk
    let noDefs := !(e.sections.any (·.type == Layout.ShType.SHT_GNU_VERDEF))
    let absent := ((e.dynamic.getD #[]).filter (·.isRpathish)).isEmpty
    let present := (Adapter.ofElfFile e).toOption.any fun v => v.dynamic.isSome
    IO.println s!"{file} first={first} meaning={firstMeaning} pathless={absent} noDefs={noDefs} adapterDynamic={present} free={originalFree b e}"
#print axioms checkFree
