import FirstBoundary
open Patchelf.Elf Patchelf.CLI FirstStage

def originalFree (b : ByteArray) (e : ElfFile) : Bool := Id.run do
  let some i := e.dynamicIdx | return true
  let some old := e.sections[i]? | return true
  return (e.phdrs.zipIdx.toList.flatMap fun x =>
    if x.1.type == Layout.PhType.PT_DYNAMIC && x.1.offset == old.offset && x.1.vaddr == old.addr
    then dynamicSizeReaders b e i x.2 else []).isEmpty

theorem checkFree (b : ByteArray) (e : ElfFile) :
    originalFree b e = true ↔ FreeGrowth b e := by
  unfold originalFree FreeGrowth
  cases s : e.dynamicIdx with
  | none => simp
  | some i => cases t : e.sections[i]? <;> simp [t] <;> grind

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
