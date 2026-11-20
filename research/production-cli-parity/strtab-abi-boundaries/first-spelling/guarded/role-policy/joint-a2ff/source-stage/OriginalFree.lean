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

#print axioms checkFree
