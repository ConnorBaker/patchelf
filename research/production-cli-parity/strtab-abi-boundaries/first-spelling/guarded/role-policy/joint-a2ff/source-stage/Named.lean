import NativeTables
open Patchelf.Elf Patchelf.Elf.ClassView
namespace FirstStage

/-- A semantic section root is its first matching name in the elected name
    table. The table and requested role are read from the source layout's
    structured payloads. The unchanged lookup can distinguish duplicates. -/
theorem named (page : Option Nat) (src : ByteArray) (e edited : ElfFile) (name : String) :
    let base := placed src e edited
    let t := syncDtStrszInFile base
    let v := electedView t
    lostMappings e base = none → layoutAlreadyValid t = true →
    (∀ ds, base.dynstr = some ds → ds.bytes.size < UInt64.size) →
    t.spliceRegionsDisjoint → ElectedGeometry t →
    ∀ (i : Nat) (hi : i < t.sections.size) (ns target : ClassView.Section),
    let s := t.sections[i]'hi
    v.sections[v.names]? = some ns → ns.kind = 3 →
    s.type ≠ Layout.ShType.SHT_NOBITS → s.type ≠ Layout.ShType.SHT_NULL →
    ns.file = ⟨s.offset.val,s.encodedSize⟩ →
    v.sections.find? (fun h => (StringTable.mk s.writeContent).lookup h.name == some name.toUTF8) = some target →
    (do let w ← view (encodeEditWith page e edited (some src)); w.section (encodeEditWith page e edited (some src)) name) =
      .ok target := by
  intro base t v mask fits width sep geometry i hi ns target s atNs kind backed active extent chosen
  have read := section_window page src e edited mask fits width sep i hi backed active
  have table : ns.file.bytes (encodeEditWith page e edited (some src)) = s.writeContent := by
    rw [extent]; exact read
  rw [elected page src e edited mask fits width sep geometry]
  change v.section _ name = _
  simp [View.section,atNs,kind,table]
  simp only [String.toUTF8_eq_toByteArray] at chosen
  rw [chosen]
  rfl
end FirstStage
#print axioms FirstStage.named
