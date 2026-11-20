import ObservedObjects
import GrowingRelocations
open Patchelf.Elf ClassView MappedPathSet
open OriginalComparison.ForceCLI
namespace FixedOrigin.Normal

/-- Successful acquisition from the original image, the typed placement and
the physical windows it supplies. The role, object, relocation and version
acquirers do not execute the path writer or read either future file. -/
structure SourceAdmission (src text : ByteArray) where
  layout : Core src text
  namesAndVersions : layout.readBoth.isOk = true
  objects : ∀ raw final, layout.readBoth = .ok (raw,final) → (layout.objectsFor raw final).isOk = true
  relocationTables : layout.relocations.isOk = true

def sourceAdmission (src text : ByteArray) : Except String (SourceAdmission src text) := do
  let p ← core src text
  let ⟨pair,hs⟩ ← StoredNeeded.marked p.readBoth
  let ⟨_,ho⟩ ← StoredNeeded.marked (p.objectsFor pair.1 pair.2)
  let ⟨_,hr⟩ ← StoredNeeded.marked p.relocations
  return ⟨p, by rw [hs]; rfl, by
    intro raw final h
    have e := Except.ok.inj (hs.symm.trans h)
    subst pair
    rw [ho]
    rfl, by rw [hr]; rfl⟩

private theorem Observed.reopen (a : Observed src text dst s)
    (relocation : retainRuntimeRelocations src dst = .ok ()) : Reopened src text dst s a.role false :=
  ⟨a.seen,a.requested,a.policy,relocation,⟨a.objects.value,a.objects.value,
    a.objects.original,a.objects.emitted,a.objects.guard⟩,a.version⟩

theorem SourceAdmission.command {text dest file : String} (a : SourceAdmission src text.toUTF8)
    (lit : Literal text dest file) :
    Publishes text dest file src a.layout.out false ∧
    ∃ raw final, Reopened src text.toUTF8 a.layout.raw a.layout.start.s raw false ∧
      Reopened src text.toUTF8 a.layout.out a.layout.start.s final false ∧
      normalize raw.meaning = normalize final.meaning ∧
      a.layout.out.extract a.layout.a.r.start a.layout.a.r.stop =
        src.extract a.layout.a.r.start a.layout.a.r.stop := by
  cases h : a.layout.readBoth with
  | error msg => have := a.namesAndVersions; simp [h, Except.isOk, Except.toBool] at this
  | ok entries =>
    cases ho : a.layout.objectsFor entries.1 entries.2 with
    | error msg => have := a.objects entries.1 entries.2 h; simp [ho, Except.isOk, Except.toBool] at this
    | ok pair =>
      cases hr : a.layout.relocations with
      | error msg => have := a.relocationTables; simp [hr, Except.isOk, Except.toBool] at this
      | ok token =>
        have before := pair.1.reopen token.down.1
        have after := pair.2.reopen token.down.2
        have pub := a.layout.literal before after lit
        exact ⟨pub.1,_,_,before,after,before.meaning.trans after.meaning.symm,pub.2.2.2⟩
end FixedOrigin.Normal
#print axioms FixedOrigin.Normal.SourceAdmission.command
