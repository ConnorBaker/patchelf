import CacheDrop
open Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases
namespace Patchelf.Elf.ResolutionCache.Phases

/-- A sufficient byte-frame resource for preserving original intrinsic
payload validity. This alone does not certify compaction or final validity. -/
def typedPayloadFrames (src : ByteArray) (ws : Words) (e : ElfFile) : Prop :=
 ∀ s ∈ e.sections, (s.type == Layout.ShType.SHT_STRTAB ||
  s.type == Layout.ShType.SHT_DYNAMIC || s.type == Layout.ShType.SHT_DYNSYM) = true →
  Licensed src ws [⟨s.offset.val,s.encodedSize⟩]
instance : Decidable (typedPayloadFrames src ws e) := by
 unfold typedPayloadFrames; exact inferInstance

theorem typedPayloadFrames.read (h : typedPayloadFrames src ws e) (s : Section)
 (member : s ∈ e.sections) (kind : (s.type == Layout.ShType.SHT_STRTAB ||
  s.type == Layout.ShType.SHT_DYNAMIC || s.type == Layout.ShType.SHT_DYNSYM) = true) :
 (Span.mk s.offset.val s.encodedSize).bytes (emit src ws) =
  (Span.mk s.offset.val s.encodedSize).bytes src := emit_read (h s member kind) (by simp)
end Patchelf.Elf.ResolutionCache.Phases

def main (args : List String) : IO Unit := do
 for file in args do
  let src ← IO.FS.readBinFile file
  let pe ← IO.ofExcept ((parse src).mapError reprStr)
  let some a := sourceReady src pe.elf | throw (IO.userError "cache source declined")
  IO.println s!"{file}: original typed payload frame={decide (typedPayloadFrames src a.x.val pe.elf)}"
#print axioms Patchelf.Elf.ResolutionCache.Phases.typedPayloadFrames.read
