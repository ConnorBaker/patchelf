import Link
import Symbols
import Patchelf.Elf.SourceInsertion.GeometrySource
import Patchelf.Elf.SourceInsertion.RowDecoder

open Patchelf Elf ClassView StoredNeeded I386Image
namespace Patchelf.Elf.ClassView.MappedPathSet.PoolSource

variable {p : Plan} {m : Model} {f : Format}
abbrev Plan.model (p : Plan) (src : ByteArray) (f : Format) : Model :=
  ⟨src,p.words,src.size,0,⟨0,⟨0,0,⟨0,0⟩,0,0⟩,⟨0,0⟩,0,{}⟩,f⟩

@[simp] theorem model_out : (p.model src f).out = emit src p.words := by
  simp [Model.out,placed,installMoves,ByteArray.copySlice_eq_append,Id.run]
  change (emit src p.words).extract 0 src.size = _
  simpa only [emit_size] using (ByteArray.extract_zero_size (b := emit src p.words))

theorem worlds (g : m.Frame) :
    phtWorlds m.v (fun i => m.v.format.field m.out m.v.format.program (m.v.phBase i)) .both =
    phtWorlds m.v m.ph .both := by
  unfold phtWorlds
  rw [show (List.range m.v.segments.size).map (fun i => m.v.format.field m.out m.v.format.program (m.v.phBase i)) =
    (List.range m.v.segments.size).map m.ph from List.map_congr_left fun i hi => m.program g i (List.mem_range.mp hi)]

def decoded (m : Model) (g : m.Frame) (s : Span) (rows : Array (Nat × Nat)) :
    Except String (PLift (m.format.rows m.out s = .ok rows)) := do
  let f := m.format
  let n := f.dynamic.size
  let ⟨bounds⟩ ← demand (s.pos+s.len≤m.size ∧ s.len%n=0 ∧ rows.size<s.len/n) "DYNAMIC extent"
  let loc := fun i => s.pos+i*n
  let ⟨live⟩ ← demand (∀ i : Fin rows.size, m.support f.dynamic (loc i) ∧ rows[i].1≠0 ∧
    m.row f.dynamic (loc i) .tag=rows[i].1 ∧ m.row f.dynamic (loc i) .value=rows[i].2) "active source words"
  let ⟨endAt⟩ ← demand (m.support f.dynamic (loc rows.size) ∧ m.row f.dynamic (loc rows.size) .tag=0)
    "source terminator"
  return ⟨CompactProof.decode_rows f m.out s rows
    (by simpa [Span.within,placed_size _ _ g.install] using bounds.1) bounds.2.1 bounds.2.2
    (fun i => by
      obtain ⟨fits,nz,t,v⟩ := live i
      rw [rowAt_eq _ _ g.install fits]
      exact ⟨nz,t,v⟩)
    ((congrFun (rowAt_eq _ _ g.install endAt.1) .tag).trans endAt.2)⟩

def mapped (m : Model) (g : m.Frame) (ls : List LoadPages) (s : Span) (va : Nat) :
    Except String (PLift (m.v.runtimeOrigin (some ls) m.out va s.len = .ok s)) := do
  let ⟨span⟩ ← demand (pageOrigin ls ⟨va,s.len⟩ = some s.pos ∧ s.pos+s.len ≤ m.size)
    "projected LOAD origin"
  have size : m.out.size=m.size := placed_size _ _ g.install
  return ⟨by simp [View.runtimeOrigin,span.1,size,need,span.2,pure,Except.pure]; rfl⟩
end Patchelf.Elf.ClassView.MappedPathSet.PoolSource
