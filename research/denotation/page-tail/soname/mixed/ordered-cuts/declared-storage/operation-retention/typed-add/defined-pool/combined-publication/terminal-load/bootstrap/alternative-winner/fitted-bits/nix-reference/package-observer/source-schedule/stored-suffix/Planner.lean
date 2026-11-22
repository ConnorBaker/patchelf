import Suffix
import Schedule
open Patchelf Elf ClassView StoredNeeded
namespace StoredSuffix

theorem fitsSuffix (sites : Array PathIndex) (text lead : ByteArray) (s : PathIndex) (old : Nat)
    (clean : visible text = text)
    (sources : ∀ a ∈ PathIndex.windows sites text s.field #[],
      a.1.pool.lookup old = some (lead++text) ∧ a.1.counted = none ∧ a.2 = text)
    : PathIndex.fits sites text s.field (old+lead.size) = true := by
  apply roleWindow
  intro a ha
  obtain ⟨atOld,uncounted,request⟩ := sources a ha
  rw [uncounted,request]
  exact (StringTable.lookup_of_stored_bytes _ _ _ (suffix atOld)).trans (congrArg some clean)

/-- A bounded suffix guarantees some assignment, even in the presence of earlier aliases. -/
theorem available (hit : PathIndex.fits sites text s.field i = true)
    (room : i < min s.pool.bytes.size (256^s.field.len)) :
    (PathIndex.choose sites text s).isSome := by
  simp only [PathIndex.choose]
  split
  · rfl
  · exact List.find?_isSome.mpr ⟨i,List.mem_range.mpr room,hit⟩

/-- All readers of this value word must accept the same number. The old-index
    preference and a better-ranked earlier match are independent of suffix existence. -/
theorem candidate (sites : Array PathIndex) (text lead : ByteArray) (s : PathIndex) (old : Nat)
    (clean : visible text = text)
    (sources : ∀ a ∈ PathIndex.windows sites text s.field #[],
      a.1.pool.lookup old = some (lead++text) ∧ a.1.counted = none ∧ a.2 = text)
    (rejected : PathIndex.fits sites text s.field s.old = false)
    (room : old+lead.size < min s.pool.bytes.size (256^s.field.len))
    (first : ∀ j < old+lead.size, PathIndex.fits sites text s.field j = false) :
    PathIndex.Candidate sites text s (old+lead.size) := by
  exact Or.inr ⟨rejected,room,fitsSuffix _ _ _ _ _ clean sources,first⟩

private def inGroup (sites : Array PathIndex) (text lead : ByteArray) (s : PathIndex) (old : Nat) : Prop :=
  ∀ a ∈ (PathIndex.windows sites text s.field #[]).toList,
    a.1.pool.lookup old = some (lead++text) ∧ a.1.counted = none ∧ a.2 = text

private instance (sites : Array PathIndex) (text lead : ByteArray) (s : PathIndex) (old : Nat) : Decidable (inGroup sites text lead s old) := by unfold inGroup; infer_instance

def check (p : Prop) [Decidable p] : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error "source suffix requirement failed"

def resources (p : MappedPathSet.Plan) (src text lead : ByteArray) (old : Nat) :
    Except String (PLift (PathIndex.Resources p.format src text p.sites (fun _ => true)
      (p.sites.toList.map (fun s => (s,old+lead.size))) p.fixed p.reads)) := do
  let i := old+lead.size
  let ⟨clean⟩ ← check (visible text = text)
  let ⟨all⟩ ← check (∀ s ∈ p.sites.toList, inGroup p.sites text lead s old ∧
      PathIndex.fits p.sites text s.field s.old = false ∧ i < min s.pool.bytes.size (256^s.field.len) ∧
      ∀ j : Fin i, PathIndex.fits p.sites text s.field j = false)
  let picked := p.sites.toList.map (fun s => (s,i))
  let ⟨ok⟩ ← check (Licensed src (PathIndex.words p.format picked ++ p.fixed) p.reads)
  return ⟨by
    refine ⟨⟨by simp [Function.comp_def],?_⟩,ok⟩
    intro s n member
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp member
    cases eq
    obtain ⟨g,prior,room,first⟩ := all s hv
    exact ⟨candidate _ _ _ _ _ clean (fun a ha => g a (by simpa using ha)) prior room
      (fun j hj => first ⟨j,hj⟩),fun _ => rfl⟩⟩

end StoredSuffix
