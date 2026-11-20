import ModeChecked
import OldQualify
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
open StoredNeeded MappedPathSet
namespace OriginalComparison

def checked (opts : Options) (src text : ByteArray) (e : ElfFile) :
    Except String ((plan : Source opts src text e) × {s : PathNameSource //
      let out := emit src plan.words
      replaceMultiplePathsBytes opts src e text = .ok (.bytes out) ∧
      pathNameSource src = .ok (some s) ∧ check src s text opts.forceRpath out = .ok out ∧
      src ≠ out ∧ (normalize s.meaning == setMeaning s.meaning text opts.forceRpath) = false ∧ VersionSupport.VersionReads src out s ∧
      (∀ p ∈ plan.words, p.1.bytes out = p.2) ∧ (∀ r ∈ plan.reads, r.bytes out = r.bytes src)}) := do
  let plan ← qualify opts src text e
  let area : Span := ⟨plan.st.offset.val,plan.st.encodedSize⟩
  let ⟨s,read,observed,changed,mismatch,versions⟩ ← VersionSupport.ModeChecked.checkedFromPlan
    src text opts.forceRpath plan.words area plan.row.value.toNat plan.slot.stop
  let ⟨w,written,kept⟩ := fromOriginal plan
  return ⟨plan,s,w,read,observed,changed,mismatch,versions,written,kept⟩

end OriginalComparison
#print axioms OriginalComparison.checked
