import Apps
namespace Patchelf.Research.Apps
open Elf Elf.ClassView

theorem worlds_rows {v : View} {a b : Nat → Slot → Nat}
    (fields : ∀ i < v.segments.size, a i = b i) : phtWorlds v a use = phtWorlds v b use := by
  have rows : (List.range v.segments.size).map a = (List.range v.segments.size).map b :=
    List.map_congr_left fun _ hi => fields _ (List.mem_range.mp hi)
  unfold phtWorlds
  rw [rows]

theorem origins_frame {src dst : ByteArray} {v : View}
    (size : dst.size = src.size) (before : view src = .ok v) (after : view dst = .ok v)
    (fields : ∀ i < v.segments.size, v.format.field dst v.format.program (v.phBase i) =
      v.format.field src v.format.program (v.phBase i)) :
    origins dst qs = origins src qs := by
  have eqWorld := worlds_rows (use := ProgramTableUse.both) fields
  have area (layers : List LoadPages) (q : Span) :
      v.runtimeOrigin (some layers) dst q.pos q.len =
      v.runtimeOrigin (some layers) src q.pos q.len := by
    cases hh : pageOrigin layers ⟨q.pos,q.len⟩ <;> simp [View.runtimeOrigin,hh,size,bind,Except.bind]
  simp only [origins,after,before,Bind.bind,Except.bind,eqWorld,area]

theorem sampled_frame {src dst : ByteArray} {o : Origins}
    (equal : ∀ area ∈ o.flatMap Prod.snd, area.bytes dst = area.bytes src) :
    sampled dst o = sampled src o := by
  apply List.map_congr_left
  intro item hi
  apply congrArg (Prod.mk item.1)
  apply List.map_congr_left
  intro a ha
  exact equal a (List.mem_flatMap.mpr ⟨item,hi,ha⟩)

theorem emit_observe {v : View} {src : ByteArray} {ws : StoredNeeded.Words}
    (before : view src = .ok v) (after : view (StoredNeeded.emit src ws) = .ok v)
    (fields : ∀ i < v.segments.size, v.format.field (StoredNeeded.emit src ws) v.format.program
        (v.phBase i) = v.format.field src v.format.program (v.phBase i))
    (read : origins src qs = .ok o) (licensed : StoredNeeded.Licensed src ws (o.flatMap Prod.snd)) :
    observe (StoredNeeded.emit src ws) qs = .ok (sampled src o) := by
  rw [observe,origins_frame StoredNeeded.emit_size before after fields,read]
  exact congrArg Except.ok (sampled_frame (fun _ h => StoredNeeded.emit_read licensed h))

#print axioms emit_observe
end Patchelf.Research.Apps
