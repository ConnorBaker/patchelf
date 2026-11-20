import ModeValidator
import ModeOutcome
import OldFlags
import ForceActionSource
import ForcedRun
import FittingOccurrence
import FittingOS
import PublicationFacts
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.CLI
namespace OriginalComparison.ForceCLI
open Patchelf.Research FreshPath
def peek (why : String) (x : Except ε α) : Except String {a // x = .ok a} :=
  match x with | .error _ => .error why | .ok a => .ok ⟨a,rfl⟩

structure FileSource (src text : ByteArray) (dest : String) (force : Bool := true) where
  pe : ParsedElf
  plan : OriginalComparison.Source (singleOptions dest false force) src text pe.elf
  roles : PathNameSource
  parseOld : parse src = .ok pe
  programs : pe.elf.phdrs = Decode.decodePhdrs src pe.elf.header.phoff.val pe.elf.header.phnum.toNat
  see : pathNameSource src = .ok (some roles)
  check : MappedPathSet.check src roles text force (emit src plan.words) = .ok (emit src plan.words)
  changed : src ≠ emit src plan.words
  mismatch : (MappedPathSet.normalize roles.meaning == MappedPathSet.setMeaning roles.meaning text force) = false
  versions : VersionSupport.VersionReads src (emit src plan.words) roles
  validation : ModeImage.Checked src plan.words pe.elf.header
  sectionNames : commandSectionNames pe.elf = .ok ()
  action : ChangedAction src text pe force
  ready : OccurrenceReady roles text
  os : ∃ a b, osPathPayloads src = .ok a ∧ osPathPayloads (emit src plan.words) = .ok b ∧ (a == b) = true
  arch : src[4]? = some 2 ∧ src[5]? = some 1 ∧ src[18]? = some 183
  kind : (pe.elf.header.objType != 2 && pe.elf.header.objType != 3) = false
  full : (FileTrailer.split src pe.elf).body = src
  skip : MappedPathSet.supported roles = false ∨ MappedPathSet.bounded roles = false
  reads : pathProgramReads src pe.elf = #[]
  chosen : let rows := (pe.elf.dynamic.getD #[]).filter (·.isRpathish)
           (decide (rows.size > 1) || rows.any fun r => r.tag != (if force then .rpath else .runpath) &&
             (pe.elf.dynstr.bind (·.lookup r.value.toNat)).any (fun old => text.size ≤ old.size)) = true

def qualifyFile (src text : ByteArray) (dest : String) (force : Bool := true) : Except String (FileSource src text dest force) := do
  let ⟨h,header⟩ ← peek "header" (Parse.parseHeader src)
  let e : ElfFile := ⟨h,Decode.decodePhdrs src h.phoff.val h.phnum.toNat,
    sectionsFromShdrs src (Decode.decodeShdrs src h.shoff.val h.shnum.toNat)⟩
  let ⟨good⟩ ← Soname.demand e.IsValid "invalid original"
  let pe : ParsedElf := ⟨e,good⟩
  have parsed : parse src = .ok pe := by
    unfold parse parseImage; rw [header]; change (if v : e.IsValid then _ else _) = _; rw [dif_pos good]; rfl
  let ⟨plan,roles,_,see,checked,changed,mismatch,versions,_,_⟩ ← OriginalComparison.checked (singleOptions dest false force) src text e
  let validator ← ModeImage.validateOriginal src plan.words h ⟨plan.license.1,by simp⟩ header plan.v.dynstr plan.poolIdx plan.lo plan.hi plan.slot.span.len text force
  let ⟨(),names⟩ ← peek "section names" (commandSectionNames e)
  let action ← changedAction src text pe force
  let ⟨ready⟩ ← occurrenceReady roles text
  let ⟨osResult⟩ ← FittingOS.qualify src plan.words
  let ⟨arch⟩ ← Soname.demand (src[4]? = some 2 ∧ src[5]? = some 1 ∧ src[18]? = some 183) "architecture"
  let ⟨kind⟩ ← Soname.demand ((e.header.objType != 2 && e.header.objType != 3) = false) "ELF type"
  let ⟨full⟩ ← Soname.demand ((FileTrailer.split src e).body = src) "unmodeled file suffix"
  let ⟨skip⟩ ← Soname.demand (MappedPathSet.supported roles = false ∨ MappedPathSet.bounded roles = false) "cleanup live"
  let ⟨reads⟩ ← Soname.demand ((pathProgramReads src e).isEmpty = true) "retained program cells"
  let rows := (e.dynamic.getD #[]).filter (·.isRpathish)
  let ⟨chosen⟩ ← Soname.demand ((decide (rows.size > 1) || rows.any fun r => r.tag != (if force then .rpath else .runpath) &&
    (e.dynstr.bind (·.lookup r.value.toNat)).any (fun old => text.size ≤ old.size)) = true) "alternate setter"
  return ⟨pe,plan,roles,parsed,rfl,see,checked,changed,mismatch,versions,validator,names,action,ready,
    by obtain ⟨a,b,x,y,z,_⟩ := osResult; exact ⟨a,b,x,y,z⟩,arch,kind,full,skip,Array.isEmpty_iff.mp reads,chosen⟩
end OriginalComparison.ForceCLI
#print axioms OriginalComparison.ForceCLI.qualifyFile
