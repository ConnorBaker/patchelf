import Patchelf.Elf.GrowEOF
open Patchelf.Elf
open Patchelf.Elf.Layout

example (e : ElfFile)
    (hSection0Null : ∀ (h : 0 < e.sections.size),
      (e.sections[0]'h).type = ShType.SHT_NULL)
    (hHeaderPhdr : e.headerPhdrDisjoint) :
    (layoutForEncoding e).spliceRegionsDisjoint := by
  apply layoutForEncoding_produces_spliceRegionsDisjoint <;> assumption

example (e : ElfFile) (j : Nat)
    (hj : j < (layoutForEncoding e).sections.size)
    (hjE : j < e.sections.size) :
    ((layoutForEncoding e).sections[j]'hj).name = (e.sections[j]'hjE).name := by
  apply layoutForEncoding_sections_name <;> assumption

example (e : ElfFile) (j : Nat)
    (hj : j < (layoutForEncoding e).sections.size)
    (hjE : j < e.sections.size) :
    ((layoutForEncoding e).sections[j]'hj).type = (e.sections[j]'hjE).type := by
  apply layoutForEncoding_sections_type <;> assumption

example (e : ElfFile) (j : Nat)
    (hj : j < (layoutForEncoding e).sections.size)
    (hjE : j < e.sections.size) :
    ((layoutForEncoding e).sections[j]'hj).content = (e.sections[j]'hjE).content := by
  apply layoutForEncoding_sections_content <;> assumption

example (e : ElfFile) (ty : ShType) :
    (layoutForEncoding e).findUniqueTypeIdx ty = e.findUniqueTypeIdx ty := by
  apply layoutForEncoding_findUniqueTypeIdx <;> assumption

example (e : ElfFile) :
    (layoutForEncoding e).dynamicIdx = e.dynamicIdx := by
  apply layoutForEncoding_dynamicIdx <;> assumption

example (e : ElfFile) :
    (layoutForEncoding e).dynsymIdx = e.dynsymIdx := by
  apply layoutForEncoding_dynsymIdx <;> assumption

example (e : ElfFile) (i? : Option Nat) :
    (layoutForEncoding e).contentAt i? = e.contentAt i? := by
  apply layoutForEncoding_contentAt <;> assumption

example (e : ElfFile) :
    (layoutForEncoding e).dynamic = e.dynamic := by
  apply layoutForEncoding_dynamic <;> assumption

example (e : ElfFile) :
    (layoutForEncoding e).dynsym = e.dynsym := by
  apply layoutForEncoding_dynsym <;> assumption

example (e : ElfFile) :
    (layoutForEncoding e).shstrtab = e.shstrtab := by
  apply layoutForEncoding_shstrtab <;> assumption

example (e : ElfFile) (name : ByteArray) :
    (layoutForEncoding e).findIdxByName name = e.findIdxByName name := by
  apply layoutForEncoding_findIdxByName <;> assumption

example (e : ElfFile) :
    (layoutForEncoding e).dynstrIdx = e.dynstrIdx := by
  apply layoutForEncoding_dynstrIdx <;> assumption

example (e : ElfFile) :
    (layoutForEncoding e).dynstr = e.dynstr := by
  apply layoutForEncoding_dynstr <;> assumption

example (e : ElfFile) :
    (layoutForEncoding e).interpIdx = e.interpIdx := by
  apply layoutForEncoding_interpIdx <;> assumption

example (e : ElfFile) (hVal : e.IsValid) :
    (layoutForEncoding e).IsValid := by
  apply layoutForEncoding_preserves_valid <;> assumption

example (e : ElfFile)
    (hLoad : e.IsLoadable)
    (hSection0Null : ∀ (h : 0 < e.sections.size),
      (e.sections[0]'h).type = ShType.SHT_NULL)
    (hHeaderPhdr : e.headerPhdrDisjoint) :
    (layoutForEncoding e).IsLoadable := by
  apply layoutForEncoding_preserves_loadable <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) (lastIdx : Nat)
    (hHeaderPhdr : e.headerPhdrDisjoint)
    (hHeaderSec  : e.headerSectionDisjoint)
    (hPhdrSec    : e.phdrSectionDisjoint) :
    (growEOFWithMainBody pageSize? e lastIdx).spliceRegionsDisjoint := by
  apply growEOFWithMainBody_produces_spliceRegionsDisjoint <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) (lastIdx : Nat) (j : Nat)
    (hj : j < (growEOFWithMainBody pageSize? e lastIdx).sections.size)
    (hjE : j < e.sections.size) :
    ((growEOFWithMainBody pageSize? e lastIdx).sections[j]'hj).name
      = (e.sections[j]'hjE).name := by
  apply (growEOFWithMainBody_sectionReads pageSize? e lastIdx).name <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) (lastIdx : Nat) (j : Nat)
    (hj : j < (growEOFWithMainBody pageSize? e lastIdx).sections.size)
    (hjE : j < e.sections.size) :
    ((growEOFWithMainBody pageSize? e lastIdx).sections[j]'hj).type
      = (e.sections[j]'hjE).type := by
  apply (growEOFWithMainBody_sectionReads pageSize? e lastIdx).kind <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) (lastIdx : Nat) (j : Nat)
    (hj : j < (growEOFWithMainBody pageSize? e lastIdx).sections.size)
    (hjE : j < e.sections.size) :
    ((growEOFWithMainBody pageSize? e lastIdx).sections[j]'hj).content
      = (e.sections[j]'hjE).content := by
  apply (growEOFWithMainBody_sectionReads pageSize? e lastIdx).content <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) (lastIdx : Nat) (ty : ShType) :
    (growEOFWithMainBody pageSize? e lastIdx).findUniqueTypeIdx ty
      = e.findUniqueTypeIdx ty := by
  apply (growEOFWithMainBody_sectionReads pageSize? e lastIdx).typeIndex <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) (lastIdx : Nat) :
    (growEOFWithMainBody pageSize? e lastIdx).dynamicIdx = e.dynamicIdx := by
  apply (growEOFWithMainBody_sectionReads pageSize? e lastIdx).dynamicIdx <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) (lastIdx : Nat) :
    (growEOFWithMainBody pageSize? e lastIdx).dynsymIdx = e.dynsymIdx := by
  apply (growEOFWithMainBody_sectionReads pageSize? e lastIdx).dynsymIdx <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) (lastIdx : Nat) (i? : Option Nat) :
    (growEOFWithMainBody pageSize? e lastIdx).contentAt i? = e.contentAt i? := by
  apply (growEOFWithMainBody_sectionReads pageSize? e lastIdx).contentAt <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) (lastIdx : Nat) :
    (growEOFWithMainBody pageSize? e lastIdx).dynamic = e.dynamic := by
  apply (growEOFWithMainBody_sectionReads pageSize? e lastIdx).dynamic <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) (lastIdx : Nat) :
    (growEOFWithMainBody pageSize? e lastIdx).dynsym = e.dynsym := by
  apply (growEOFWithMainBody_sectionReads pageSize? e lastIdx).dynsym <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) (lastIdx : Nat) :
    (growEOFWithMainBody pageSize? e lastIdx).shstrtab = e.shstrtab := by
  apply (growEOFWithMainBody_sectionReads pageSize? e lastIdx).nameStrings <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) (lastIdx : Nat) (name : ByteArray) :
    (growEOFWithMainBody pageSize? e lastIdx).findIdxByName name
      = e.findIdxByName name := by
  apply (growEOFWithMainBody_sectionReads pageSize? e lastIdx).nameIndex <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) (lastIdx : Nat) :
    (growEOFWithMainBody pageSize? e lastIdx).dynstrIdx = e.dynstrIdx := by
  apply (growEOFWithMainBody_sectionReads pageSize? e lastIdx).dynstrIdx <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) (lastIdx : Nat) :
    (growEOFWithMainBody pageSize? e lastIdx).dynstr = e.dynstr := by
  apply (growEOFWithMainBody_sectionReads pageSize? e lastIdx).dynstr <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) (lastIdx : Nat)
    (hVal : e.IsValid) :
    (growEOFWithMainBody pageSize? e lastIdx).IsValid := by
  apply growEOFWithMainBody_preserves_valid <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) (lastIdx : Nat) :
    (growEOFWithMainBody pageSize? e lastIdx).interpIdx = e.interpIdx := by
  apply (growEOFWithMainBody_sectionReads pageSize? e lastIdx).interpIdx <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) (lastIdx : Nat)
    (hLoad : e.IsLoadable)
    (hHeaderPhdr : e.headerPhdrDisjoint)
    (hHeaderSec : e.headerSectionDisjoint)
    (hPhdrSec : e.phdrSectionDisjoint) :
    (growEOFWithMainBody pageSize? e lastIdx).IsLoadable := by
  apply growEOFWithMainBody_preserves_loadable <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) (j : Nat)
    (hj : j < (growEOFWithFreshPtLoad pageSize? e).sections.size)
    (hjE : j < e.sections.size) :
    ((growEOFWithFreshPtLoad pageSize? e).sections[j]'hj).name
      = (e.sections[j]'hjE).name := by
  apply (growEOFWithFreshPtLoad_sectionReads pageSize? e).name <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) (j : Nat)
    (hj : j < (growEOFWithFreshPtLoad pageSize? e).sections.size)
    (hjE : j < e.sections.size) :
    ((growEOFWithFreshPtLoad pageSize? e).sections[j]'hj).type
      = (e.sections[j]'hjE).type := by
  apply (growEOFWithFreshPtLoad_sectionReads pageSize? e).kind <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) (j : Nat)
    (hj : j < (growEOFWithFreshPtLoad pageSize? e).sections.size)
    (hjE : j < e.sections.size) :
    ((growEOFWithFreshPtLoad pageSize? e).sections[j]'hj).content
      = (e.sections[j]'hjE).content := by
  apply (growEOFWithFreshPtLoad_sectionReads pageSize? e).content <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) (ty : ShType) :
    (growEOFWithFreshPtLoad pageSize? e).findUniqueTypeIdx ty
      = e.findUniqueTypeIdx ty := by
  apply (growEOFWithFreshPtLoad_sectionReads pageSize? e).typeIndex <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) :
    (growEOFWithFreshPtLoad pageSize? e).dynamicIdx = e.dynamicIdx := by
  apply (growEOFWithFreshPtLoad_sectionReads pageSize? e).dynamicIdx <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) :
    (growEOFWithFreshPtLoad pageSize? e).dynsymIdx = e.dynsymIdx := by
  apply (growEOFWithFreshPtLoad_sectionReads pageSize? e).dynsymIdx <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) (i? : Option Nat) :
    (growEOFWithFreshPtLoad pageSize? e).contentAt i? = e.contentAt i? := by
  apply (growEOFWithFreshPtLoad_sectionReads pageSize? e).contentAt <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) :
    (growEOFWithFreshPtLoad pageSize? e).dynamic = e.dynamic := by
  apply (growEOFWithFreshPtLoad_sectionReads pageSize? e).dynamic <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) :
    (growEOFWithFreshPtLoad pageSize? e).dynsym = e.dynsym := by
  apply (growEOFWithFreshPtLoad_sectionReads pageSize? e).dynsym <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) :
    (growEOFWithFreshPtLoad pageSize? e).shstrtab = e.shstrtab := by
  apply (growEOFWithFreshPtLoad_sectionReads pageSize? e).nameStrings <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) (name : ByteArray) :
    (growEOFWithFreshPtLoad pageSize? e).findIdxByName name
      = e.findIdxByName name := by
  apply (growEOFWithFreshPtLoad_sectionReads pageSize? e).nameIndex <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) :
    (growEOFWithFreshPtLoad pageSize? e).dynstrIdx = e.dynstrIdx := by
  apply (growEOFWithFreshPtLoad_sectionReads pageSize? e).dynstrIdx <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) :
    (growEOFWithFreshPtLoad pageSize? e).dynstr = e.dynstr := by
  apply (growEOFWithFreshPtLoad_sectionReads pageSize? e).dynstr <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile)
    (hVal : e.IsValid)
    (hPhdrFit : (e.phdrs.size + 1) < UInt16.size) :
    (growEOFWithFreshPtLoad pageSize? e).IsValid := by
  apply growEOFWithFreshPtLoad_preserves_valid <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile)
    (hCan : canAddFreshPtLoad e = true)
    (hHeaderSec  : e.headerSectionDisjoint) :
    (growEOFWithFreshPtLoad pageSize? e).spliceRegionsDisjoint := by
  apply growEOFWithFreshPtLoad_produces_spliceRegionsDisjoint <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) :
    (growEOFWithFreshPtLoad pageSize? e).interpIdx = e.interpIdx := by
  apply (growEOFWithFreshPtLoad_sectionReads pageSize? e).interpIdx <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile)
    (hLoad : e.IsLoadable)
    (hPhdrFit : (e.phdrs.size + 1) < UInt16.size)
    (hCan : canAddFreshPtLoad e = true)
    (hHeaderSec : e.headerSectionDisjoint) :
    (growEOFWithFreshPtLoad pageSize? e).IsLoadable := by
  apply growEOFWithFreshPtLoad_preserves_loadable <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile)
    (hHeaderSec  : e.headerSectionDisjoint) (sharedTable : Bool := false) :
    (growEOFWithFreshPtLoadReloc pageSize? e sharedTable).spliceRegionsDisjoint := by
  apply growEOFWithFreshPtLoadReloc_produces_spliceRegionsDisjoint <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) (j : Nat)
    (hj : j < (growEOFWithFreshPtLoadReloc pageSize? e).sections.size)
    (hjE : j < e.sections.size) :
    ((growEOFWithFreshPtLoadReloc pageSize? e).sections[j]'hj).name
      = (e.sections[j]'hjE).name := by
  apply (growEOFWithFreshPtLoadReloc_sectionReads pageSize? e).name <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) (j : Nat)
    (hj : j < (growEOFWithFreshPtLoadReloc pageSize? e).sections.size)
    (hjE : j < e.sections.size) :
    ((growEOFWithFreshPtLoadReloc pageSize? e).sections[j]'hj).type
      = (e.sections[j]'hjE).type := by
  apply (growEOFWithFreshPtLoadReloc_sectionReads pageSize? e).kind <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) (j : Nat)
    (hj : j < (growEOFWithFreshPtLoadReloc pageSize? e).sections.size)
    (hjE : j < e.sections.size) :
    ((growEOFWithFreshPtLoadReloc pageSize? e).sections[j]'hj).content
      = (e.sections[j]'hjE).content := by
  apply (growEOFWithFreshPtLoadReloc_sectionReads pageSize? e).content <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) (ty : ShType) :
    (growEOFWithFreshPtLoadReloc pageSize? e).findUniqueTypeIdx ty
      = e.findUniqueTypeIdx ty := by
  apply (growEOFWithFreshPtLoadReloc_sectionReads pageSize? e).typeIndex <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) :
    (growEOFWithFreshPtLoadReloc pageSize? e).dynamicIdx = e.dynamicIdx := by
  apply (growEOFWithFreshPtLoadReloc_sectionReads pageSize? e).dynamicIdx <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) :
    (growEOFWithFreshPtLoadReloc pageSize? e).dynsymIdx = e.dynsymIdx := by
  apply (growEOFWithFreshPtLoadReloc_sectionReads pageSize? e).dynsymIdx <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) (i? : Option Nat) :
    (growEOFWithFreshPtLoadReloc pageSize? e).contentAt i? = e.contentAt i? := by
  apply (growEOFWithFreshPtLoadReloc_sectionReads pageSize? e).contentAt <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) :
    (growEOFWithFreshPtLoadReloc pageSize? e).dynamic = e.dynamic := by
  apply (growEOFWithFreshPtLoadReloc_sectionReads pageSize? e).dynamic <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) :
    (growEOFWithFreshPtLoadReloc pageSize? e).dynsym = e.dynsym := by
  apply (growEOFWithFreshPtLoadReloc_sectionReads pageSize? e).dynsym <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) :
    (growEOFWithFreshPtLoadReloc pageSize? e).shstrtab = e.shstrtab := by
  apply (growEOFWithFreshPtLoadReloc_sectionReads pageSize? e).nameStrings <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) (name : ByteArray) :
    (growEOFWithFreshPtLoadReloc pageSize? e).findIdxByName name
      = e.findIdxByName name := by
  apply (growEOFWithFreshPtLoadReloc_sectionReads pageSize? e).nameIndex <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) :
    (growEOFWithFreshPtLoadReloc pageSize? e).dynstrIdx = e.dynstrIdx := by
  apply (growEOFWithFreshPtLoadReloc_sectionReads pageSize? e).dynstrIdx <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) :
    (growEOFWithFreshPtLoadReloc pageSize? e).dynstr = e.dynstr := by
  apply (growEOFWithFreshPtLoadReloc_sectionReads pageSize? e).dynstr <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile)
    (hVal : e.IsValid)
    (hPhdrFit : (e.phdrs.size + 1) < UInt16.size) :
    (growEOFWithFreshPtLoadReloc pageSize? e).IsValid := by
  apply growEOFWithFreshPtLoadReloc_preserves_valid <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) :
    (growEOFWithFreshPtLoadReloc pageSize? e).interpIdx = e.interpIdx := by
  apply (growEOFWithFreshPtLoadReloc_sectionReads pageSize? e).interpIdx <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile)
    (hLoad : e.IsLoadable)
    (hPhdrFit : (e.phdrs.size + 1) < UInt16.size)
    (hHeaderSec : e.headerSectionDisjoint) :
    (growEOFWithFreshPtLoadReloc pageSize? e).IsLoadable := by
  apply growEOFWithFreshPtLoadReloc_preserves_loadable <;> assumption

example (pageSize? : Option Nat) (e : ElfFile)
    (hSection0Null : ∀ (h : 0 < e.sections.size),
      (e.sections[0]'h).type = ShType.SHT_NULL)
    (hHeaderPhdr : e.headerPhdrDisjoint)
    (hHeaderShdr : e.headerShdrDisjoint)
    (hPhdrShdr   : e.phdrShdrDisjoint)
    (hHeaderSec  : e.headerSectionDisjoint)
    (hPhdrSec    : e.phdrSectionDisjoint) :
    (growEOFWith pageSize? e).spliceRegionsDisjoint := by
  apply growEOFWith_produces_spliceRegionsDisjoint <;> assumption

example (pageSize? : Option Nat) (e : ElfFile)
    (hVal : e.IsValid)
    (hPhdrFit : (e.phdrs.size + 1) < UInt16.size) :
    (growEOFWith pageSize? e).IsValid := by
  apply growEOFWith_preserves_valid <;> assumption

example (pageSize? : Option Nat) (e : ElfFile)
    (hLoad : e.IsLoadable)
    (hPhdrFit : (e.phdrs.size + 1) < UInt16.size)
    (hSection0Null : ∀ (h : 0 < e.sections.size),
      (e.sections[0]'h).type = ShType.SHT_NULL)
    (hHeaderPhdr : e.headerPhdrDisjoint)
    (hHeaderSec  : e.headerSectionDisjoint)
    (hPhdrSec    : e.phdrSectionDisjoint) :
    (growEOFWith pageSize? e).IsLoadable := by
  apply growEOFWith_preserves_loadable <;> assumption

example (pageSize? : Option Nat) (e : ElfFile) :
    (growEOFWith pageSize? e).dynstr = e.dynstr := by
  apply growEOFWith_dynstr <;> assumption

example (pageSize? : Option Nat) (e : ElfFile) :
    (growEOFWith pageSize? e).dynamic = e.dynamic := by
  apply growEOFWith_dynamic <;> assumption

example (pageSize? : Option Nat) (e : ElfFile)
    (hCoh : e.dynStrszCoherent) : (growEOFWith pageSize? e).dynStrszCoherent := by
  apply growEOFWith_preserves_dynStrszCoherent <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) (lastIdx : Nat) :
    (growEOFWithMainBody pageSize? e lastIdx).sections.map (·.content)
      = e.sections.map (·.content) := by
  apply growEOFWithMainBody_sections_map_content <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) :
    (growEOFWithFreshPtLoad pageSize? e).sections.map (·.content)
      = e.sections.map (·.content) := by
  apply growEOFWithFreshPtLoad_sections_map_content <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) :
    (growEOFWithFreshPtLoadReloc pageSize? e).sections.map (·.content)
      = e.sections.map (·.content) := by
  apply growEOFWithFreshPtLoadReloc_sections_map_content <;> assumption

example (e : ElfFile) :
    (layoutForEncoding e).sections.map (·.content) = e.sections.map (·.content) := by
  apply layoutForEncoding_sections_map_content <;> assumption

example (pageSize? : Option Nat) (e : ElfFile) :
    (growEOFWith pageSize? e).sections.map (·.content) = e.sections.map (·.content) := by
  apply growEOFWith_sections_map_content <;> assumption

example (pageSize? : Option Nat) (e : ElfFile) (j : Nat)
    (hj : j < (growEOFWith pageSize? e).sections.size) (hjE : j < e.sections.size) :
    ((growEOFWith pageSize? e).sections[j]'hj).content = (e.sections[j]'hjE).content := by
  apply growEOFWith_sections_content <;> assumption

example (pageSize? : Option Nat) (e : ElfFile) (j : Nat)
    (hj : j < (growEOFWith pageSize? e).sections.size) (hjE : j < e.sections.size) :
    ((growEOFWith pageSize? e).sections[j]'hj).type = (e.sections[j]'hjE).type := by
  apply growEOFWith_sections_type <;> assumption

example
    (phdrs : Array Patchelf.Elf.ProgramHeader)
    (lastIdx? : Option Nat) (f m : Nat) (ii di : Option Nat) (ns : Array Section)
    (a b c : Nat) (i : Nat)
    (hi : i < (retargetPtPhdr (updatePhdrsAfterMove phdrs lastIdx? f m ii di ns) a b c).size)
    (hiE : i < phdrs.size) :
    ((retargetPtPhdr (updatePhdrsAfterMove phdrs lastIdx? f m ii di ns) a b c)[i]'hi).type
      = (phdrs[i]'hiE).type := by
  apply retarget_update_type <;> assumption

example
    (phdrs : Array Patchelf.Elf.ProgramHeader)
    (lastIdx? : Option Nat) (f m : Nat) {ii : Option Nat} (di : Option Nat) (ns : Array Section)
    (a b c : Nat) (i : Nat)
    (hi : i < (retargetPtPhdr (updatePhdrsAfterMove phdrs lastIdx? f m ii di ns) a b c).size)
    (hiE : i < phdrs.size)
    (hPhT : (phdrs[i]'hiE).type = PhType.PT_INTERP)
    {iS : Nat} (hIdx : ii = some iS) (hS : iS < ns.size) :
    ((retargetPtPhdr (updatePhdrsAfterMove phdrs lastIdx? f m ii di ns) a b c)[i]'hi).offset
      = (ns[iS]'hS).offset := by
  apply retarget_update_pt_interp <;> assumption

example
    (phdrs : Array Patchelf.Elf.ProgramHeader)
    (lastIdx? : Option Nat) (f m : Nat) (ii : Option Nat) {di : Option Nat} (ns : Array Section)
    (a b c : Nat) (i : Nat)
    (hi : i < (retargetPtPhdr (updatePhdrsAfterMove phdrs lastIdx? f m ii di ns) a b c).size)
    (hiE : i < phdrs.size)
    (hPhT : (phdrs[i]'hiE).type = PhType.PT_DYNAMIC)
    {iS : Nat} (hIdx : di = some iS) (hS : iS < ns.size) :
    ((retargetPtPhdr (updatePhdrsAfterMove phdrs lastIdx? f m ii di ns) a b c)[i]'hi).offset
      = (ns[iS]'hS).offset := by
  apply retarget_update_pt_dynamic <;> assumption

example
    (phdrs : Array Patchelf.Elf.ProgramHeader)
    (lastIdx? : Option Nat) (f m : Nat) (ii di : Option Nat) (ns : Array Section)
    (a b c : Nat) (i : Nat)
    (hi : i < (retargetPtPhdr (updatePhdrsAfterMove phdrs lastIdx? f m ii di ns) a b c).size)
    (hiE : i < phdrs.size)
    (hPhT : (phdrs[i]'hiE).type = PhType.PT_LOAD) :
    ((retargetPtPhdr (updatePhdrsAfterMove phdrs lastIdx? f m ii di ns) a b c)[i]'hi).type
      = (phdrs[i]'hiE).type ∧
    ((retargetPtPhdr (updatePhdrsAfterMove phdrs lastIdx? f m ii di ns) a b c)[i]'hi).offset
      = (phdrs[i]'hiE).offset ∧
    ((retargetPtPhdr (updatePhdrsAfterMove phdrs lastIdx? f m ii di ns) a b c)[i]'hi).vaddr
      = (phdrs[i]'hiE).vaddr ∧
    ((retargetPtPhdr (updatePhdrsAfterMove phdrs lastIdx? f m ii di ns) a b c)[i]'hi).align
      = (phdrs[i]'hiE).align := by
  apply retarget_update_pt_load <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) (lastIdx : Nat) (i : Nat)
    (hi : i < (growEOFWithMainBody pageSize? e lastIdx).phdrs.size)
    (hiE : i < e.phdrs.size) :
    ((growEOFWithMainBody pageSize? e lastIdx).phdrs[i]'hi).type
      = (e.phdrs[i]'hiE).type := by
  apply growEOFWithMainBody_phdr_type <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) (lastIdx : Nat) (i : Nat)
    (hi : i < (growEOFWithMainBody pageSize? e lastIdx).phdrs.size)
    (hiE : i < e.phdrs.size)
    (hPhT : (e.phdrs[i]'hiE).type = PhType.PT_INTERP)
    {iS : Nat} (hIdx : e.interpIdx = some iS)
    (hS : iS < (growEOFWithMainBody pageSize? e lastIdx).sections.size) :
    ((growEOFWithMainBody pageSize? e lastIdx).phdrs[i]'hi).offset
      = ((growEOFWithMainBody pageSize? e lastIdx).sections[iS]'hS).offset := by
  apply growEOFWithMainBody_phdr_pt_interp <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) (lastIdx : Nat) (i : Nat)
    (hi : i < (growEOFWithMainBody pageSize? e lastIdx).phdrs.size)
    (hiE : i < e.phdrs.size)
    (hPhT : (e.phdrs[i]'hiE).type = PhType.PT_DYNAMIC)
    {iS : Nat} (hIdx : e.dynamicIdx = some iS)
    (hS : iS < (growEOFWithMainBody pageSize? e lastIdx).sections.size) :
    ((growEOFWithMainBody pageSize? e lastIdx).phdrs[i]'hi).offset
      = ((growEOFWithMainBody pageSize? e lastIdx).sections[iS]'hS).offset := by
  apply growEOFWithMainBody_phdr_pt_dynamic <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) (lastIdx : Nat) (i : Nat)
    (hi : i < (growEOFWithMainBody pageSize? e lastIdx).phdrs.size)
    (hiE : i < e.phdrs.size)
    (hPhT : (e.phdrs[i]'hiE).type = PhType.PT_LOAD) :
    ((growEOFWithMainBody pageSize? e lastIdx).phdrs[i]'hi).type = (e.phdrs[i]'hiE).type ∧
    ((growEOFWithMainBody pageSize? e lastIdx).phdrs[i]'hi).offset = (e.phdrs[i]'hiE).offset ∧
    ((growEOFWithMainBody pageSize? e lastIdx).phdrs[i]'hi).vaddr = (e.phdrs[i]'hiE).vaddr ∧
    ((growEOFWithMainBody pageSize? e lastIdx).phdrs[i]'hi).align = (e.phdrs[i]'hiE).align := by
  apply growEOFWithMainBody_phdr_pt_load <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) (i : Nat)
    (hi : i < (growEOFWithFreshPtLoad pageSize? e).phdrs.size)
    (hiE : i < e.phdrs.size) :
    ((growEOFWithFreshPtLoad pageSize? e).phdrs[i]'hi).type = (e.phdrs[i]'hiE).type := by
  apply growEOFWithFreshPtLoad_phdr_lt_type <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) (i : Nat)
    (hi : i < (growEOFWithFreshPtLoad pageSize? e).phdrs.size)
    (hiE : i < e.phdrs.size)
    (hPhT : (e.phdrs[i]'hiE).type = PhType.PT_INTERP)
    {iS : Nat} (hIdx : e.interpIdx = some iS)
    (hS : iS < (growEOFWithFreshPtLoad pageSize? e).sections.size) :
    ((growEOFWithFreshPtLoad pageSize? e).phdrs[i]'hi).offset
      = ((growEOFWithFreshPtLoad pageSize? e).sections[iS]'hS).offset := by
  apply growEOFWithFreshPtLoad_phdr_lt_pt_interp <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) (i : Nat)
    (hi : i < (growEOFWithFreshPtLoad pageSize? e).phdrs.size)
    (hiE : i < e.phdrs.size)
    (hPhT : (e.phdrs[i]'hiE).type = PhType.PT_DYNAMIC)
    {iS : Nat} (hIdx : e.dynamicIdx = some iS)
    (hS : iS < (growEOFWithFreshPtLoad pageSize? e).sections.size) :
    ((growEOFWithFreshPtLoad pageSize? e).phdrs[i]'hi).offset
      = ((growEOFWithFreshPtLoad pageSize? e).sections[iS]'hS).offset := by
  apply growEOFWithFreshPtLoad_phdr_lt_pt_dynamic <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) (i : Nat)
    (hi : i < (growEOFWithFreshPtLoad pageSize? e).phdrs.size)
    (hiE : i < e.phdrs.size)
    (hPhT : (e.phdrs[i]'hiE).type = PhType.PT_LOAD) :
    ((growEOFWithFreshPtLoad pageSize? e).phdrs[i]'hi).type = (e.phdrs[i]'hiE).type ∧
    ((growEOFWithFreshPtLoad pageSize? e).phdrs[i]'hi).offset = (e.phdrs[i]'hiE).offset ∧
    ((growEOFWithFreshPtLoad pageSize? e).phdrs[i]'hi).vaddr = (e.phdrs[i]'hiE).vaddr ∧
    ((growEOFWithFreshPtLoad pageSize? e).phdrs[i]'hi).align = (e.phdrs[i]'hiE).align := by
  apply growEOFWithFreshPtLoad_phdr_lt_pt_load <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) (i : Nat)
    (hi : i < (growEOFWithFreshPtLoadReloc pageSize? e).phdrs.size)
    (hiE : i < e.phdrs.size) :
    ((growEOFWithFreshPtLoadReloc pageSize? e).phdrs[i]'hi).type = (e.phdrs[i]'hiE).type := by
  apply growEOFWithFreshPtLoadReloc_phdr_lt_type <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) (i : Nat)
    (hi : i < (growEOFWithFreshPtLoadReloc pageSize? e).phdrs.size)
    (hiE : i < e.phdrs.size)
    (hPhT : (e.phdrs[i]'hiE).type = PhType.PT_INTERP)
    {iS : Nat} (hIdx : e.interpIdx = some iS)
    (hS : iS < (growEOFWithFreshPtLoadReloc pageSize? e).sections.size) :
    ((growEOFWithFreshPtLoadReloc pageSize? e).phdrs[i]'hi).offset
      = ((growEOFWithFreshPtLoadReloc pageSize? e).sections[iS]'hS).offset := by
  apply growEOFWithFreshPtLoadReloc_phdr_lt_pt_interp <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) (i : Nat)
    (hi : i < (growEOFWithFreshPtLoadReloc pageSize? e).phdrs.size)
    (hiE : i < e.phdrs.size)
    (hPhT : (e.phdrs[i]'hiE).type = PhType.PT_DYNAMIC)
    {iS : Nat} (hIdx : e.dynamicIdx = some iS)
    (hS : iS < (growEOFWithFreshPtLoadReloc pageSize? e).sections.size) :
    ((growEOFWithFreshPtLoadReloc pageSize? e).phdrs[i]'hi).offset
      = ((growEOFWithFreshPtLoadReloc pageSize? e).sections[iS]'hS).offset := by
  apply growEOFWithFreshPtLoadReloc_phdr_lt_pt_dynamic <;> assumption

example
    (pageSize? : Option Nat) (e : ElfFile) (i : Nat)
    (hi : i < (growEOFWithFreshPtLoadReloc pageSize? e).phdrs.size)
    (hiE : i < e.phdrs.size)
    (hPhT : (e.phdrs[i]'hiE).type = PhType.PT_LOAD) :
    ((growEOFWithFreshPtLoadReloc pageSize? e).phdrs[i]'hi).type = (e.phdrs[i]'hiE).type ∧
    ((growEOFWithFreshPtLoadReloc pageSize? e).phdrs[i]'hi).offset = (e.phdrs[i]'hiE).offset ∧
    ((growEOFWithFreshPtLoadReloc pageSize? e).phdrs[i]'hi).vaddr = (e.phdrs[i]'hiE).vaddr ∧
    ((growEOFWithFreshPtLoadReloc pageSize? e).phdrs[i]'hi).align = (e.phdrs[i]'hiE).align := by
  apply growEOFWithFreshPtLoadReloc_phdr_lt_pt_load <;> assumption
