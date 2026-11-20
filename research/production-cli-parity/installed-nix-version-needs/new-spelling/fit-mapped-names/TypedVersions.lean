import SlotVersion
import TypedSlot
open Patchelf.Elf ClassView MappedRequirements
open Patchelf.Research.FittingSlot
namespace VersionSupport.PoolRecords

/-- GNU providers and auxiliaries resolved in the actual typed setter result's string pool.
The DYNAMIC and record bytes in this equation are the original reader's bytes. -/
theorem Slot.typed_role (s : Slot) (src : ByteArray) (v : View) (r : PathNameRole)
    (base : Nat) (template : ElfFile) (e : ValidElfFile) (mode : Bool)
    (h : e.dynamic.isSome) (defs : Option (SourceDefinitions src))
    (root : Root r base) (owner : r.pool = e.dynstr.bytes)
    (pick : exclusivePath? src template e defs (some s.text) = some (s.start,s.stop))
    (fits : s.fits ⟨r.pool⟩)
    (source : readDemandChain v src r.layers ⟨r.pool⟩ base = .ok es)
    (pass : s.namesOK (image v src r base) es = true)
    (geometry : ∀ row ∈ es, ∀ span ∈ row.reads, base ≤ span.pos ∧
      span.pos % 4 = 0 ∧ span.pos + 16 ≤ 256^v.format.word) :
    let actual := replacePathBytes src template e mode s.text h defs
    PathVersionNeeds.role src v {r with pool := actual.dynstr.bytes} = PathVersionNeeds.role src v r := by
  dsimp only
  obtain ⟨pool,grow,off,bytes,_,_,effect⟩ := actual_fitting src template e mode s.text h defs
    s.start s.stop pick fits.1 (by simpa [owner] using fits.2.1) fits.2.2
  rw [effect]
  let t := {r with pool := pool.bytes}
  apply s.role (image v src r base) (image v src t base) r t rfl rfl root root rfl (Nat.le_refl _)
    source fits pass
  · dsimp [image,t,Slot.pool]; rw [bytes,owner]
  · intro row hr span hs
    obtain ⟨lo,align,fit⟩ := geometry row hr span hs
    have stay : translate (image v src r base) (image v src t base) span.pos = span.pos := by
      simp only [translate,image]; omega
    simp only [Backed,stay]
    exact ⟨lo,align,fit,rfl⟩
end VersionSupport.PoolRecords
#print axioms VersionSupport.PoolRecords.Slot.typed_role
