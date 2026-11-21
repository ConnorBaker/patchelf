import Runtime
import Patchelf.Elf.MipsRuntime
open Patchelf Elf ClassView Fields
namespace Fields.Columns
/-- Program-world selection depends only on the bounded ordered PHT fields. -/
theorem worlds_congr (v : View) (a b : Nat → Slot → Nat) (use : ProgramTableUse)
    (same : ∀ i < v.segments.size, a i=b i) :
    phtWorlds v a use=phtWorlds v b use := by
  have rows : (List.range v.segments.size).map a=(List.range v.segments.size).map b := by
    apply List.map_congr_left
    intro i hi
    exact same i (List.mem_range.mp hi)
  simp only [phtWorlds,rows]

/-- The actual post-insertion page worlds are computed from original scheduled
PHT fields. This includes page eligibility, order and both PHT origins. -/
theorem worlds (v : View) (p : PlacementImage) (m : Move) (es : List Assignment)
    (hp : Profile p m es) (g : Geometry v p m es) (em : p.emit=.ok out)
    (use : ProgramTableUse := .both) :
    (do let w ← view out
        phtWorlds w (fun i => w.format.field out w.format.program (w.phBase i)) use)=
    phtWorlds (projected v p es) (progs v p es) use := by
  rw [fresh v p m es hp g em]
  simp only [bind,Except.bind]
  apply worlds_congr
  intro i hi
  exact phtFields v p m es hp g em ⟨i,hi⟩
end Fields.Columns
#print axioms Fields.Columns.worlds
