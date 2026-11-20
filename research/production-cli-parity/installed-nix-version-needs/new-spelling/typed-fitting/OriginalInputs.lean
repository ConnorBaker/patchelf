import TypedCommand
import Enroll
open Patchelf.Elf Patchelf.Elf.Adapter Patchelf.CLI
namespace Patchelf.Research.FittingSlot
deriving instance DecidableEq for DynamicSection
def fact (p : Prop) [Decidable p] : Option (PLift p) := if h : p then some ⟨h⟩ else none

def pick (o : Option α) : Option { a // o = some a } :=
  match o with | some a => some ⟨a,rfl⟩ | none => none

def okUnit (e : Except ε Unit) : Option (PLift (e = .ok ())) :=
  match e with | .ok () => some ⟨rfl⟩ | .error _ => none

structure Accepted (src text : ByteArray) (e : ElfFile) (mode : Bool) where
  typed : ValidElfFile
  pool : Nat
  dyn : Nat
  start : Nat
  stop : Nat
  before : FitBefore src e typed mode text pool dyn start stop

def original (src text : ByteArray) (e : ElfFile) (mode : Bool) : Option (Accepted src text e mode) := do
  match ah : ofElfFile e with
  | .error _ => none
  | .ok v => do
    let ⟨base⟩ ← certify e v
    let ⟨pi,ix⟩ ← pick (e.dynstrIdx)
    let ⟨k,ik⟩ ← pick (e.dynamicIdx)
    let ⟨d,hd⟩ ← pick (v.dynamic)
    let ⟨rows,hr⟩ ← pick (e.dynamic)
    let ⟨(lo,hi),slot⟩ ← pick (exclusivePath? src e v none (some text))
    let ⟨hp⟩ ← fact (pi < e.sections.size)
    let ⟨hk⟩ ← fact (k < e.sections.size)
    let ⟨tp⟩ ← fact ((e.sections[pi]'hp).type = Layout.ShType.SHT_STRTAB)
    let ⟨extent⟩ ← fact ((e.sections[pi]'hp).encodedSize = v.dynstr.bytes.size)
    let ⟨hh⟩ ← fact (pi ≠ e.header.shstrndx.toNat)
    let ⟨ip⟩ ← fact (e.interpIdx ≠ some pi)
    let ⟨loHi⟩ ← fact (lo ≤ hi)
    let ⟨inB⟩ ← fact (hi < v.dynstr.bytes.size)
    let ⟨size⟩ ← fact (text.size ≤ hi-lo)
    let off : Fin v.dynstr.size := ⟨lo,Nat.lt_of_le_of_lt loHi inB⟩
    let ⟨same⟩ ← fact (d.setRpathTag mode off = d)
    let ⟨orig⟩ ← fact (e.dynstr = some v.dynstr.toTable)
    let ⟨coh⟩ ← fact e.dynStrszCoherent
    let ⟨valid⟩ ← fact (layoutAlreadyValid e = true)
    let ⟨check⟩ ← okUnit (requirePathPool src e)
    let ⟨nonempty⟩ ← fact ((e.dynstr.any (·.bytes.isEmpty) ||
      (e.dynamic.getD #[]).any (fun r => r.tag == .strsz && r.value == 0)) = false)
    let paths := (e.dynamic.getD #[]).filter (·.isRpathish)
    let ⟨ch⟩ ← fact ((paths.size == 1 && paths[0]?.any (fun r => r.tag ==
      (if mode then .rpath else .runpath) && (e.dynstr.bind (·.lookup r.value.toNat)) == some text)) = false)
    let ⟨defs⟩ ← fact (e.sections.any (·.type == Layout.ShType.SHT_GNU_VERDEF) = false)
    let q : PoolOwner e pi := ⟨fun _ => tp,ix,hh,by intro j hj eq; subst eq; exact ip hj⟩
    return ⟨v,pi,k,lo,hi,⟨⟨q,hp,extent⟩,orig,base,ah,slot,loHi,inB,size,⟨d,off,hd,rfl,same⟩,
      ik,⟨rows,hr⟩,hk,coh,valid,check,nonempty,ch,defs⟩⟩
end Patchelf.Research.FittingSlot
