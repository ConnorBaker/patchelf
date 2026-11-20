import SectionPublic
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.Encoder
namespace FirstStage
deriving instance DecidableEq for Except
deriving instance DecidableEq for Format
deriving instance DecidableEq for Span
deriving instance DecidableEq for ClassView.Section

def requireFact (why : String) (p : Prop) [Decidable p] : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error why

def geometry? (e : ElfFile) : Except String (PLift (ElectedGeometry e)) := do
  let s := rows e.sections.size (sectionAt e)
  let ns := headerWord e .shstrndx
  let ⟨a⟩ ← requireFact "format" (identify e.header.write = .ok little)
  let ⟨b⟩ ← requireFact "header" (headerWord e .phoff = e.header.phoff.val ∧ headerWord e .shoff = e.header.shoff.val ∧
      headerWord e .phnum = e.phdrs.size ∧ headerWord e .shnum = e.sections.size ∧
      headerWord e .phentsize = Layout.phdrSize ∧ headerWord e .shentsize = Layout.shdrSize)
  let ⟨c⟩ ← requireFact "shape" (little.header.size ≤ e.header.write.size ∧ (headerWord e .kind = 2 ∨ headerWord e .kind = 3) ∧
      ns < e.sections.size ∧ headerWord e .version = 1 ∧ headerWord e .ehsize = little.header.size)
  let ⟨windows⟩ ← requireFact "windows" (∀ i : Fin e.sections.size,
      (sectionAt e i).kind = 8 ∨ (sectionAt e i).file.within (encodedFileSize e) = true)
  let ⟨strings⟩ ← requireFact "name bounds" (∀ i : Fin s.size, 0 < i.val → s[i].name ≠ 0 →
      s[i].name < (if ns == 0 then 0 else ((s[ns]?).map (·.file.len)).getD 0))
  return ⟨⟨⟨a,b⟩,c.1,c.2.1,c.2.2.1,c.2.2.2.1,c.2.2.2.2,fun i h => windows ⟨i,h⟩,
    fun i h => strings ⟨i,h⟩⟩⟩

def direct? (src : ByteArray) (e edited : ElfFile) : Except String (PLift (Direct src e edited)) := do
  let b := placed src e edited
  let t := syncDtStrszInFile b
  let ⟨mask⟩ ← requireFact "mapping" (lostMappings e b = none)
  let ⟨fits⟩ ← requireFact "layout" (layoutAlreadyValid t = true)
  let ⟨sized⟩ ← requireFact "width" ((b.dynstr.map (fun ds => decide (ds.bytes.size < UInt64.size))).getD true = true)
  let ⟨sep⟩ ← requireFact "splice" (t.spliceRegionsDisjoint)
  let geometry ← geometry? t
  return ⟨⟨mask,fits,fun ds h => by change b.dynstr = some ds at h; simpa [h] using sized,sep,geometry.down⟩⟩

def backed? (t : ElfFile) (i : Nat) : Except String (Backed t) := do
  let some r := (electedView t).sections[i]? | throw "missing class record"
  let ⟨inside⟩ ← requireFact "missing section" (i < t.sections.size)
  let s := t.sections[i]
  let ⟨h⟩ ← requireFact "unbacked" (s.type ≠ Layout.ShType.SHT_NOBITS ∧ s.type ≠ Layout.ShType.SHT_NULL ∧
      r.file = ⟨s.offset.val,s.encodedSize⟩)
  return ⟨⟨i,inside⟩,r,h.1,h.2.1,h.2.2⟩

end FirstStage
