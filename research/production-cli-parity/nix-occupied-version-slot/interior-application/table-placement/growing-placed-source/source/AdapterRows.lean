import PatchRunpath
import Patchelf.Elf.OpToElfFactor
open Patchelf.Elf Patchelf.Elf.Adapter
namespace FixedOrigin.GrowingNames.Transport

private def check (p : Prop) [Decidable p] (msg : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error msg

private theorem strContent (e : ElfFile) (s : StringSection) (i : Nat) (diff : e.dynstrIdx ≠ some i) :
    (applyDynstr e s).contentAt (some i) = e.contentAt (some i) := by
  unfold applyDynstr
  cases h : e.dynstrIdx with
  | none => rfl
  | some j => exact ElfFile.updateSectionContent_contentAt_some_ne _ _ _ _ (by rintro rfl; exact diff h)

private theorem symContent (e : ElfFile) {s : StringSection} (symbols : Option (SymbolSection s))
    (i : Nat) (diff : e.dynsymIdx ≠ some i) :
    (applyDynsym e symbols).contentAt (some i) = e.contentAt (some i) := by
  unfold applyDynsym applyOpt
  cases h : e.dynsymIdx with
  | none => rfl
  | some j =>
    cases symbols with
    | none => rfl
    | some x => exact ElfFile.updateSectionContent_contentAt_some_ne _ _ _ _ (by rintro rfl; exact diff h)

def adapterRows (e : ElfFile) (typed : ValidElfFile) (raw : Array DynEntry)
    (td : DynamicSection typed.dynstr) (active : typed.dynamic = some td)
    (orig : e.dynamic = some raw) :
    Except String (PLift ((toElfFile e typed).dynamic = some (patchDynamicEntries raw td))) := do
  let some i := e.dynamicIdx | throw "original DYNAMIC index"
  let ⟨idx⟩ ← check (e.dynamicIdx = some i) "original dynamic owner"
  let ds := applyDynstr e typed.dynstr
  let base := applyDynsym ds typed.dynsym
  let beforeInterp := applyVerneed (applyGnuHash (applySysvHash (applyVersym
    (applyDynamic base (some td)) typed.versym) typed.sysvHash) typed.gnuHash) typed.verneed
  let ⟨sep⟩ ← check (e.dynstrIdx ≠ some i ∧ ds.dynsymIdx ≠ some i ∧
    base.dynamicIdx = some i ∧ beforeInterp.interpIdx ≠ some i) "aliased typed updates"
  let final := toElfFile e typed
  let ⟨geom⟩ ← check (final.dynamicIdx = some i ∧ i < final.sections.size) "typed dynamic coordinates"
  have src : base.dynamic = some raw := by
    unfold ElfFile.dynamic at orig ⊢
    rw [idx] at orig
    rw [sep.2.2.1]
    simpa only [base,symContent _ _ _ sep.2.1,ds,strContent _ _ _ sep.1] using orig
  have sections : final.sections = (applyInterp beforeInterp typed.interp).sections := by
    simp only [final,toElfFile,active,ds,base,beforeInterp]
  have bound : i < (applyInterp beforeInterp typed.interp).sections.size := sections ▸ geom.2
  have model := toElfFile_content_at_dynamicIdx e typed td i sep.2.2.1 raw src
    (fun j h same => sep.2.2.2 (same ▸ h)) bound
  have hit : (final.sections[i]'geom.2).content = .dynamic (patchDynamicEntries raw td) := by
    simpa only [sections] using model
  return ⟨by
    change final.dynamic = _
    unfold ElfFile.dynamic
    rw [geom.1]
    simp only [ElfFile.contentAt,Option.bind_some,dif_pos geom.2,hit]⟩
end FixedOrigin.GrowingNames.Transport
#print axioms FixedOrigin.GrowingNames.Transport.adapterRows
