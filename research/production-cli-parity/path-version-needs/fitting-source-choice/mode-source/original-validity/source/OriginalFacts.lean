import RetagValidation
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.CLI
open Patchelf.Research.FittingSlot
namespace OriginalComparison.ModeValidity
namespace FactEquality
deriving instance DecidableEq for StringTable
end FactEquality

def demand (p : Prop) [Decidable p] (why : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error why

structure OriginalFacts (e : ElfFile) (pi : Nat) (old : StringSection) (text : ByteArray) (lo hi : Nat) : Type where
  size : SourceSize e pi old.bytes.size
  pool : e.dynstr = some old.toTable
  original : OriginalValidation e
  ordered : lo ≤ hi
  bound : hi < old.bytes.size
  fits : text.size ≤ hi-lo
  first : old.bytes[0]? = some 0
  positive : 0 < lo

def originalFacts (e : ElfFile) (pi : Nat) (old : StringSection) (text : ByteArray) (lo hi : Nat) :
    Except String (OriginalFacts e pi old text lo hi) := do
  let ⟨inside⟩ ← demand (pi < e.sections.size) "original pool owner is out of bounds"
  let ⟨typed⟩ ← demand ((e.sections[pi]'inside).type = Layout.ShType.SHT_STRTAB) "original pool owner is not STRTAB"
  let ⟨idx⟩ ← demand (e.dynstrIdx = some pi) "original pool owner differs from elected dynstr"
  let ⟨header⟩ ← demand (pi ≠ e.header.shstrndx.toNat) "original pool aliases section names"
  let ⟨interp⟩ ← demand (e.interpIdx ≠ some pi) "original pool aliases interpreter"
  let ⟨length⟩ ← demand ((e.sections[pi]'inside).encodedSize = old.bytes.size) "original pool size differs"
  let ⟨pool⟩ ← demand (e.dynstr = some old.toTable) "original typed pool differs"
  let ⟨valid⟩ ← demand e.IsValid "original ELF is invalid"
  let ⟨layout⟩ ← demand (layoutAlreadyValid e = true) "original ELF layout is unsupported"
  let ⟨ip⟩ ← demand e.ptInterpAgreement "original INTERP views disagree"
  let ⟨dy⟩ ← demand e.ptDynamicAgreement "original DYNAMIC views disagree"
  let ⟨congruence⟩ ← demand e.segmentCongruence "original LOAD congruence fails"
  let ⟨loads⟩ ← demand e.sectionFileInSomePtLoad "original allocated sections lack backing"
  let ⟨ordered⟩ ← demand (lo ≤ hi) "reversed original spelling interval"
  let ⟨bound⟩ ← demand (hi < old.bytes.size) "original spelling stop is out of bounds"
  let ⟨fits⟩ ← demand (text.size ≤ hi-lo) "requested spelling exceeds original interval"
  let ⟨first⟩ ← demand (old.bytes[0]? = some 0) "original pool lacks initial NUL"
  let ⟨positive⟩ ← demand (0 < lo) "spelling overlaps original initial NUL"
  let size : SourceSize e pi old.bytes.size :=
    ⟨⟨fun _ => typed,idx,header,fun _ hj eq => interp (eq ▸ hj)⟩,inside,length⟩
  return ⟨size,pool,⟨valid,layout,ip,dy,congruence,loads⟩,ordered,bound,fits,first,positive⟩

theorem OriginalFacts.valid (o : OriginalFacts e pi old text lo hi)
    (dyn : Array DynEntry) (rows : e.dynamic = some dyn)
    (idx : e.dynamicIdx = some di) (inside : di < e.sections.size) (force : Bool) :
    let t := (putPool e pi ⟨rewritePathRange old.bytes lo hi text⟩).updateSectionContent di
      (.dynamic (dyn.map (retag force)))
    t.IsValid ∧ validateElfFile t = .ok () :=
  canonical_valid o.size o.pool o.original o.ordered o.bound o.fits o.first o.positive dyn rows idx inside force
end OriginalComparison.ModeValidity
