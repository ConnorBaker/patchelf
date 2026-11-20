import GNUReach
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.MappedVersym Patchelf.Research.HashReach

def attachSource (x : Except String α) : Except String {v // x = .ok v} :=
  match x with
  | .ok v => .ok ⟨v,rfl⟩
  | .error e => .error e

def sourceFact (p : Prop) [Decidable p] : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error "source does not supply the stated GNU chain witness"

private def bit (f : Format) (read : Reader) (chains first i : Nat) :=
  (read (chains+4*(i-first)) 4).toOption.map fun w => (f.read w 0 4).testBit 0

private theorem bit_word {f : Format} {read : Reader} (h : bit f read c s i = some b) :
    ∃ w, read (c+4*(i-s)) 4 = .ok w ∧ (f.read w 0 4).testBit 0 = b := by
  cases found : read (c+4*(i-s)) 4 with
  | error e => simp [bit,found,Except.toOption] at h
  | ok w =>
    exact ⟨w,rfl,Option.some.inj (by simpa only [bit,found,Except.toOption,Option.map] using h)⟩

/-- Validate an original-file terminal and upper bound, plus a chosen actually reached ordinal. -/
def certifyGNU (f : Format) (read : Reader) (addr limit stop bucket k : Nat) :
    Except String (PLift (gnuExportCount f read addr limit = .ok (stop+1) ∧ k < stop+1)) := do
  let ⟨header,hh⟩ ← attachSource (read addr 16)
  let buckets := f.read header 0 4
  let first := f.read header 4 4
  let blooms := f.read header 8 4
  let start := addr+16+4*blooms
  let chains := start+4*buckets
  let ⟨nz⟩ ← sourceFact (buckets ≠ 0)
  let ⟨shape⟩ ← sourceFact ((decide (blooms>0) && (blooms &&& (blooms-1) == 0)) = true)
  let ⟨bloom,hb⟩ ← attachSource (read (addr+16) (4*blooms))
  let ⟨live⟩ ← sourceFact (bloom.data.all (· == 0) = false)
  let ⟨heads,hw⟩ ← attachSource (read start (4*buckets))
  let head := fun i => f.read heads (4*i) 4
  let last := (List.range' 0 buckets).foldl (fun n i => max n (head i)) 0
  let ⟨valid⟩ ← sourceFact (∀ i : Fin buckets, head i = 0 ∨ first ≤ head i ∧ head i < limit)
  let ⟨positive⟩ ← sourceFact (last ≠ 0)
  let ⟨inside⟩ ← sourceFact (last ≤ stop ∧ stop < limit)
  let ⟨before⟩ ← sourceFact (∀ i : Fin stop, last ≤ i → bit f read chains first i = some false)
  let ⟨term⟩ ← sourceFact (bit f read chains first stop = some true)
  let ⟨idx⟩ ← sourceFact (bucket < buckets)
  let ⟨starts⟩ ← sourceFact (head bucket ≠ 0 ∧ head bucket ≤ k)
  let ⟨reachable⟩ ← sourceFact (∀ i : Fin k, head bucket ≤ i → bit f read chains first i = some false)
  let proof := gnu_reaches f read addr limit header bloom heads stop hh nz shape hb live hw
    (fun i hi => valid ⟨i,hi⟩) positive inside (fun i h j => bit_word (before ⟨i,j⟩ h)) (bit_word term)
  return ⟨proof.1,proof.2 bucket idx k ⟨starts.1,starts.2,fun i h j => bit_word (reachable ⟨i,j⟩ h)⟩⟩

