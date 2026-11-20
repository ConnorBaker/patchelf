import CheckedCache

namespace Patchelf.Research.NeededPublic
open Elf CLI StoredNeeded

private def fact (p : Prop) [Decidable p] (why : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error why

private def parseStage (src : ByteArray) : Except String {pe // parse src = .ok pe} := do
  let ⟨pe,h⟩ ← marked ((parse src).mapError reprStr)
  return ⟨pe,by cases he : parse src <;> simp_all [Except.mapError]⟩

private def availableNote (src : ByteArray) (e : ElfFile) :
    Except String (Σ i : Nat, {note // CacheRoom src e i note}) := do
  let ⟨i,idx⟩ ← stored (e.findIdxByName ResolutionCache.sectionName.toUTF8)
  let ⟨note,sel⟩ ← stored (e.sections[i]?)
  let ⟨bound⟩ ← fact (i ≠ 0 ∧ e.header.shstrndx.toNat ≠ i ∧ note.offset.val + note.encodedSize ≤ src.size ∧
    e.header.phoff.val + e.phdrs.size*56 ≤ src.size ∧ e.header.shoff.val + e.sections.size*64 ≤ src.size ∧
    (∀ s ∈ e.sections, s.type.raw ≠ 17 ∧ s.type.raw ≠ 18) ∧
    (∀ s ∈ e.sections, s.type = Layout.ShType.SHT_SYMTAB ∨ s.type = Layout.ShType.SHT_DYNSYM →
      s.encodedSize % 24 = 0)) "cache metadata"
  return ⟨i,note,by
    obtain ⟨i0,nam,noteFit,ph,sh,plain,sym⟩ := bound
    exact ⟨idx,i0,nam,sel,noteFit,ph,sh,plain,sym⟩⟩

local instance : DecidableEq Auxiliary :=
  inferInstanceAs (DecidableEq (Nat × Nat × Nat × Names))
local instance : DecidableEq VersionRequirements :=
  inferInstanceAs (DecidableEq (List (Nat × List Auxiliary)))

/-- Interpret the real cache result as a fresh substitution source. No stage
    parses or validates the final replacement bytes to construct the witness. -/
def checkStages (src old new : ByteArray) : Except String (CheckedCache src old new) := do
  let ⟨pe,sp⟩ ← parseStage src
  let ⟨kind⟩ ← fact (pe.elf.header.objType = 2 ∨ pe.elf.header.objType = 3) "input file type"
  let ⟨empty⟩ ← fact ((pathProgramReads src pe.elf).isEmpty = true) "retained source program"
  let parts := FileTrailer.split src pe.elf
  let ⟨body⟩ ← fact (parts.body = src) "trailer"
  let ⟨holes⟩ ← fact ((parts.holes.filter (FileTrailer.hasData src)).isEmpty = true) "nonempty unowned hole"
  let ⟨i,note,room⟩ ← availableNote src pe.elf
  let ⟨r?,hr⟩ ← marked (NeededReplacement.request src pe.elf [(old,new)])
  let ⟨r,hr'⟩ ← stored r?
  let ⟨scrub⟩ ← fact (r.invalidate = true) "request keeps the cache"
  let ⟨(mid,ix),drop⟩ ← marked (ResolutionCache.removeWithProgramMap src pe.elf)
  let ⟨mp,mpRead⟩ ← parseStage mid
  let ⟨emptyM⟩ ← fact ((pathProgramReads mid mp.elf).isEmpty = true) "retained intermediate program"
  let ⟨gone⟩ ← fact (mp.elf.findIdxByName ResolutionCache.sectionName.toUTF8 = none) "cache remains"
  let p ← fromSource mid [(old,new)]
  let ⟨active⟩ ← fact (mp.elf.phdrs.any (·.type == Layout.PhType.PT_DYNAMIC) = true) "intermediate runtime table"
  let ⟨changed⟩ ← fact ((p.owners.map (action [(old,new)]) == p.owners) = false) "unchanged request"
  let ⟨obs,hobs⟩ ← marked (interpret src)
  let ⟨same⟩ ← fact (obs = (p.owners,p.versions)) "cache altered names or requirements"
  let ⟨sourceRuntime⟩ ← fact (pe.elf.phdrs.any (·.type == Layout.PhType.PT_DYNAMIC) = true) "source runtime table"
  let ⟨h,ready⟩ ← NeededValidation.qualify mid p.words
  return ⟨pe,sp,kind,Array.isEmpty_iff.mp empty,body,holes,i,note,room,mid,ix,drop,mp,mpRead,
    Array.isEmpty_iff.mp emptyM,gone,p,active,changed,r,hr.trans (congrArg Except.ok hr'),scrub,
    hobs.trans (congrArg Except.ok same),sourceRuntime,h,ready⟩

def certifiedStages (src x y : ByteArray) : Except String
    {out // (∃ owners versions, interpret src = .ok (owners,versions) ∧
      interpret out = .ok (owners.map (action [(x,y)]),versions)) ∧
      ∀ old new dest i m w, operandBytes old 2 true i = .ok x m →
        operandBytes new 3 true m = .ok y w → dest.startsWith "@" = false →
        dest ≠ "" → Reached src w → main (argv old new dest) i = command dest out w} := do
  let c ← checkStages src x y
  return ⟨emit c.mid c.plan.words,by
    obtain ⟨_,_,_,meaning⟩ := c.plan.replacement c.mp.elf c.active c.changed none
    exact ⟨⟨_,_,c.retained,meaning⟩,c.process⟩⟩

end Patchelf.Research.NeededPublic
