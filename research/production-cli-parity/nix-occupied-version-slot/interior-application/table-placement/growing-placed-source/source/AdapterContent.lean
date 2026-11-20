import Patchelf.Elf.Adapter
open Patchelf.Elf Patchelf.Elf.Adapter
namespace FixedOrigin.AdapterContent
attribute [local irreducible] ElfFile.contentAt ElfFile.updateSectionContent
private abbrev E := Except String
private def initial (t : ElfFile) (typed : ValidElfFile) (i : Nat) :=
  if t.dynstrIdx = some i then some (SectionContent.strtab ⟨typed.dynstr.bytes⟩) else t.contentAt (some i)

private theorem initial_at (t : ElfFile) (typed : ValidElfFile) (i : Nat) (fit : i < t.sections.size) :
    (applyDynstr t typed.dynstr).contentAt (some i) = initial t typed i := by
  obtain pool | ⟨j,pool⟩ := Option.eq_none_or_eq_some t.dynstrIdx
  · simp [applyDynstr,initial,pool]
  · by_cases hit : i = j
    · subst j
      simp [applyDynstr,initial,pool,ElfFile.contentAt,fit,ElfFile.updateSectionContent_getElem_self]
    · simp [applyDynstr,initial,pool,Ne.symm hit,ElfFile.updateSectionContent_contentAt_some_ne _ _ _ _ hit]

private def opt (e : ElfFile) (idx : Option Nat) (val : Option α) (mk : α → SectionContent) (i : Nat) :
    E (PLift ((applyOpt e idx val mk).contentAt (some i) = e.contentAt (some i))) := do
  match val,idx with
  | none,none | none,some _ => return ⟨rfl⟩
  | some _,none => return ⟨rfl⟩
  | some v,some j =>
    if h : i ≠ j then return ⟨ElfFile.updateSectionContent_contentAt_some_ne e j (mk v) i h⟩
    else throw "adapter writes elected section"

private def dyn (e : ElfFile) {ds : StringSection} (val : Option (DynamicSection ds)) (i : Nat) :
    E (PLift ((applyDynamic e val).contentAt (some i) = e.contentAt (some i))) := do
  match h : e.dynamicIdx, val with
  | none,_ => return ⟨by simp [applyDynamic,h]⟩
  | some _,none => return ⟨by simp [applyDynamic,h]⟩
  | some j,some d =>
    if apart : i ≠ j then
      return ⟨by cases he : e.dynamic <;> simp [applyDynamic,h,he,ElfFile.updateSectionContent_contentAt_some_ne _ _ _ _ apart]⟩
    else throw "DYNAMIC owns elected section"

def content (template : ElfFile) (typed : ValidElfFile) (i : Nat) :
    E (PLift ((toElfFile template typed).contentAt (some i) = initial template typed i)) := do
  if fit : i < template.sections.size then
    let ds := applyDynstr template typed.dynstr
    let sy := applyDynsym ds typed.dynsym
    let dy := applyDynamic sy typed.dynamic
    let vs := applyVersym dy typed.versym
    let hs := applySysvHash vs typed.sysvHash
    let gh := applyGnuHash hs typed.gnuHash
    let vn := applyVerneed gh typed.verneed
    let ⟨s⟩ ← opt ds ds.dynsymIdx typed.dynsym (fun x => .dynsym (x.symbols.map symbolOfTyped)) i
    let ⟨d⟩ ← dyn sy typed.dynamic i
    let ⟨v⟩ ← opt dy dy.versymIdx typed.versym .versym i
    let ⟨h⟩ ← opt vs vs.sysvHashIdx typed.sysvHash (fun x => .raw Layout.ShType.SHT_HASH (by decide) (SysVHashTable.write x.table)) i
    let ⟨g⟩ ← opt hs hs.gnuHashIdx typed.gnuHash (fun x => .raw Layout.ShType.SHT_GNU_HASH (by decide) (GnuHashTable.write x.table)) i
    let ⟨n⟩ ← opt gh gh.verneedIdx typed.verneed (fun x => .raw Layout.ShType.SHT_GNU_VERNEED (by decide)
      (writeVerneedInto x (gh.verneedRaw.getD ByteArray.empty))) i
    let ⟨p⟩ ← opt vn vn.interpIdx typed.interp (fun x => .raw Layout.ShType.SHT_PROGBITS (by decide) x.toBytes) i
    have outer : (toElfFile template typed).contentAt (some i) = (applyInterp vn typed.interp).contentAt (some i) := by
      unfold ElfFile.contentAt; rfl
    return ⟨outer.trans (p.trans (n.trans (g.trans (h.trans (v.trans (d.trans (s.trans (initial_at _ _ _ fit))))))))⟩
  else throw "original section index out of range"
end FixedOrigin.AdapterContent
#print axioms FixedOrigin.AdapterContent.content
