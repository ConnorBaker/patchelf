import RuntimeElection
import ShiftedRelocations
open Patchelf Elf ClassView Fields
namespace Patchelf.Research.MipsGrowth.Sole
open DirectRelocations Columns
structure Resources (v : View) (p : PlacementImage) (m : Move) (es : List Assignment) (rows : Rows) : Prop where
  format : v.format=p.format
  windows : ∀ a n, Selected rows a n → ∃ (area : Span) (i : Fin (projected v p es).segments.size),
    v.backing p.staged a n=.ok area ∧ area.len=n ∧ Frame p m es area ∧ Surfaced p area=area ∧
    SoleMapping (progs v p es) (projected v p es).segments.size (p.staged.size+p.advance) a area i

theorem forward (v : View) (p : PlacementImage) (m : Move) (es : List Assignment)
    (hp : Profile p m es) (g : Geometry v p m es) (source : Resources v p m es rows)
    (coordinates : ∀ k∈tags, coord rows k=coord changed k)
    (reading : v.observeRelocationRows p.staged none rows sample=.ok tables) :
    ∃ out, p.emit=.ok out ∧ view out=.ok (projected v p es) ∧
      (projected v p es).observeRelocationRows out none changed sample=.ok tables := by
  obtain ⟨out,emit,_,_,_,frame⟩ := image p m es hp
  have bytes (a n : Nat) (selected : Selected rows a n) :
      v.runtimeBytes none p.staged a n=(projected v p es).runtimeBytes none out a n := by
    obtain ⟨area,i,old,length,kept,stationary,mapping⟩ := source.windows a n selected
    have target := sourceBacking v p m es hp g emit a area i mapping
    rw [length] at target
    have payload := frame area kept
    rw [stationary] at payload
    simp only [View.runtimeBytes,View.runtimeOrigin,old,target]
    exact congrArg Except.ok payload.symm
  have observation := ResolutionCache.Phases.Relocations.observe v (projected v p es) p.staged out rows source.format bytes
  refine ⟨out,emit,fresh v p m es hp g emit,?_⟩
  rw [←observe_eq (projected v p es) out out rows changed sample coordinates (fun _ _ _ => rfl)]
  exact observation ▸ reading
end Patchelf.Research.MipsGrowth.Sole
