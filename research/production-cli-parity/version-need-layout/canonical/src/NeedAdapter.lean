import NeedApply
import NeedPayload
import Patchelf.Elf.Ops.ReplaceNeeded
namespace Patchelf.Research.NeedCanonical
open Elf

theorem elected_raw (e : ElfFile) (idx : e.verneedIdx = some i) (rows : Array Verneed) :
    (applyNeeds e rows).verneedRaw = some (payload rows) := by
  let content := SectionContent.raw Layout.ShType.SHT_GNU_VERNEED (by decide) (payload rows)
  obtain ⟨hi,kind⟩ := e.findUniqueTypeIdx_section_type _ _ idx
  have loc := e.updateSectionContent_findUniqueTypeIdx i content Layout.ShType.SHT_GNU_VERNEED
    (fun _ => kind.symm)
  have active : (e.updateSectionContent i content).verneedIdx = some i := loc.trans idx
  have updated : applyNeeds e rows = e.updateSectionContent i content := by
    simp [applyNeeds,Adapter.applyVerneed,Adapter.applyOpt,idx,content,payload]
  rw [updated,ElfFile.verneedRaw,active,ElfFile.contentAt]
  simp [hi,e.updateSectionContent_getElem_self,content]

def readNeeds (e : ElfFile) := e.verneedRaw.map fun bytes =>
  (Decode.decodeVerneedChain bytes 0 (bytes.size / 16)).map meaning

theorem read_after_apply (e : ElfFile) (idx : e.verneedIdx = some i) (rows : Array Verneed)
    (fit : Fits rows) : readNeeds (applyNeeds e rows) = some (rows.map meaning) := by
  simp [readNeeds,elected_raw e idx,decode_section rows fit,layout_meaning]

def wantedFile (ds : StringSection) (old : String) (newIndex : UInt32) (r : Verneed) :=
  if ds.toTable.lookup r.vn_file.toNat = some old.toUTF8 then newIndex else r.vn_file

theorem replacement (e : ElfFile) (idx : e.verneedIdx = some i) (v : VerneedSection)
    (ds : StringSection) (old : String) (newIndex : UInt32) (fit : Fits v.entries) :
    readNeeds (applyNeeds e (v.rewriteVnFile ds old newIndex).entries) = some
      (v.entries.map fun r => (r.vn_version,wantedFile ds old newIndex r,r.aux.map auxMeaning)) := by
  unfold VerneedSection.rewriteVnFile
  apply Eq.trans (read_after_apply e idx _ ?_)
  · congr 1
    rw [Array.map_map]
    apply congrArg (fun f => v.entries.map f)
    funext r
    unfold wantedFile
    simp only [Function.comp_apply,StringSection.lookup]
    split
    next h => cases o : ds.toTable.lookup r.vn_file.toNat with
              | none => rfl
              | some val => by_cases eq : val = old.toUTF8 <;> simp only [eq,if_true,if_false,Option.some.injEq,meaning]
    next h =>
      have none : ds.toTable.lookup r.vn_file.toNat = none := by
        simp [StringTable.lookup,show ¬r.vn_file.toNat < ds.bytes.size by exact h]
      rw [none]; rfl
  · intro r hr
    obtain ⟨r',hx,eq⟩ := Array.mem_map.mp hr
    subst r
    have bound := fit r' hx
    split <;> try assumption
    split <;> try assumption
    split <;> assumption
end Patchelf.Research.NeedCanonical
