import Qualified
import I386Process
open Patchelf Elf CLI ClassView ClassLiteral GroupDispatch I386Image
namespace I386Construction

private def OriginalMeaning.realization (m : OriginalMeaning src text force code out) :
    I386Process.Realization src text out force code where
  original := m.before
  finalView := m.meaning.final
  staged := m.staged
  elf32 := m.elf32
  little := m.little
  machine := m.machine
  originalRead := m.seen
  stage := m.header
  edit := m.meaning.construction
  imports := m.meaning.imports
  cache := Or.inr m.meaning.cache
  abi := m.meaning.abi
  objects := m.meaning.objects
  relocs := m.meaning.relocations
  os := m.meaning.os
  names := m.names
  finalRead := m.meaning.read
  before := m.meaning.oldRoles
  after := m.meaning.newRoles
  readBefore := m.meaning.originalRows
  readAfter := m.meaning.finalRows
  count := m.meaning.count
  each := m.meaning.each

/-- Read the original once through the existing qualifier. The witness carries
    the actual command continuation and full observations at the emitted bytes. -/
def mainCommand (src : ByteArray) (text : String) (linux force : Bool) :
    Except String {out // Nonempty (OriginalMeaning src text.toUTF8 force (if linux then 3 else 0) out) ∧
      ∀ {dest file : String}, Names text dest file → ∀ order,
        I386Process.Action src out text (if linux then "Linux" else "SYSV") dest file force order} := do
  let result ← qualified src text.toUTF8 force (if linux then 3 else 0)
  return ⟨result.val,result.property,by
    obtain ⟨m⟩ := result.property
    intro dest file n
    cases linux
    · exact I386Process.process (abi := OsAbi.ofByte 0) m.realization n sysvChars.1 sysvChars.2 sysv
    · exact I386Process.process (abi := OsAbi.ofByte 3) m.realization n linuxChars.1 linuxChars.2 GroupDispatch.linux⟩
theorem sameQualification (src : ByteArray) (text : String) (linux force : Bool) :
    Subtype.val <$> mainCommand src text linux force =
      Subtype.val <$> qualified src text.toUTF8 force (if linux then 3 else 0) := by
  unfold mainCommand
  cases h : qualified src text.toUTF8 force (if linux then 3 else 0) <;> rfl
end I386Construction
#print axioms I386Construction.mainCommand
