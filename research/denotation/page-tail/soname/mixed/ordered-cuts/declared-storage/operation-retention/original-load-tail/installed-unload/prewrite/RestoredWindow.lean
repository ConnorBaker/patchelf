import Pad
open Patchelf Elf ClassView LoadTail FileTrailer
namespace TrailerPad

/-- The geometry must elect the affine file origin throughout the enrolled interval.
    A successful read beyond the physical end is limited to the final partial page. -/
theorem actual (src body : ByteArray) (old : ElfFile) (parts : Input) (g k addr : Nat)
    (trailer : t = src.extract parts.body.size src.size)
    (changed : (padded body g == parts.body) = false)
    (cut : parts.body.size ≤ src.size) (empty : parts.holes.filter (hasData src) = #[])
    (parsed : parse (padded body g) = .ok pe)
    (inside : (ownership (padded body g) pe.elf).stop ≤ (padded body g).size)
    (elected : world (padded body g ++ t) m 4096 = .ok (v,ls,origin))
    (affine : ∀ i < k, initialByte ls (addr+i) = .file (body.size+i))
    (page : ∀ i < k, body.size+i < Layout.roundUp (padded body g ++ t).size 4096) :
    ∃ out, restore src old parts (padded body g) = .ok out ∧ out = padded body g ++ t ∧
      world out m 4096 = .ok (v,ls,origin) ∧
      ((∀ i < k, point out ls (addr+i) = .ok 0) ↔ minimum t k ≤ g) := by
  refine ⟨_, (restored changed cut empty parsed inside).trans (by rw [trailer]), rfl, elected, ?_⟩
  rw [← zero_window_iff body t g k]
  apply forall_congr'; intro i
  apply forall_congr'; intro hi
  rw [point_file (affine i hi) (page i hi), Except.ok.injEq]

theorem zero_backing (e : initialByte ls x = .zero) : point b ls x = .ok 0 := by
  simp [point,initialOffset,e,bind,Except.bind,pure,Except.pure]
end TrailerPad
#print axioms TrailerPad.actual
