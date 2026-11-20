import Patchelf.CLI.Flags

open Patchelf.Elf

/-- Evaluate the retained 3836 source conditions using this build's actual
    parser and owner election, then ask the real removal operation. -/
def geometry (src : ByteArray) : Except String (Nat × Nat) := do
  let pe ← (parse src).mapError reprStr
  let e := pe.elf
  let some i ← ResolutionCache.removalIndex src e | throw "missing owner"
  let some note := e.sections[i]? | throw "missing section"
  unless i ≠ 0 ∧ e.header.shstrndx.toNat ≠ i ∧ note.offset.val + note.encodedSize ≤ src.size ∧
    e.header.phoff.val + e.phdrs.size*56 ≤ src.size ∧ e.header.shoff.val + e.sections.size*64 ≤ src.size ∧
    (∀ s ∈ e.sections, s.type.raw ≠ 17 ∧ s.type.raw ≠ 18) ∧
    (∀ s ∈ e.sections, s.type = Layout.ShType.SHT_SYMTAB ∨ s.type = Layout.ShType.SHT_DYNSYM →
      s.encodedSize % 24 = 0) do throw "outside the old removal geometry"
  let view ← ClassView.view src
  return (i,(← view.runtimeCacheNotes src).length)

#eval show IO Unit from do
  let some name ← IO.getEnv "NEEDED_INPUT" | throw (IO.userError "missing input")
  let src ← IO.FS.readBinFile ⟨name⟩
  let g ← IO.ofExcept (geometry src)
  let pe ← IO.ofExcept ((parse src).mapError reprStr)
  match ResolutionCache.removeWithProgramMap src pe.elf with
  | .error reason => IO.println (repr (g,reason))
  | .ok _ => throw (IO.userError "expected a checked-removal refusal")
