import RelocatedTail

namespace ElfDenotation.RelocatedTail
open Growth Growth.FormatSpec NameOnly.RuntimeCore

private theorem row_window (target source : Buffer) (order : ScalarDescriptionProbe.ByteOrder)
    (new old : Nat) (targetFits : new+16 ≤ target.size) (sourceFits : old+16 ≤ source.size)
    (same : ∀ j, j < 16 → target.byte (new+j) = source.byte (old+j)) :
    ((Schema.readRow order (dynamic .elf64) new).run target).value =
      ((Schema.readRow order (dynamic .elf64) old).run source).value := by
  have tf : (⟨new⟩ : Span (rowSize (dynamic .elf64))).Fits target := targetFits
  have sf : (⟨old⟩ : Span (rowSize (dynamic .elf64))).Fits source := sourceFits
  have bytes : (fun i : Fin 16 => target.byte (new+i.val)) =
      (fun i : Fin 16 => source.byte (old+i.val)) := by
    funext i
    exact same i.val i.isLt
  simp only [Schema.readRow, Bind.bind, GrowRead.bind, GrowRead.bindRun,
    GrowRead.readSpan, tf, sf, ↓reduceIte, Pure.pure, GrowRead.pure]
  exact congrArg (fun b : Fin 16 → UInt8 =>
    (Except.ok ((Schema.interpret order (dynamic .elf64)) b) : Except String _)) bytes

private theorem prefix_window (target source : Buffer) (order : ScalarDescriptionProbe.ByteOrder)
    (fuel new old : Nat) (targetFits : new+16*fuel ≤ target.size)
    (sourceFits : old+16*fuel ≤ source.size)
    (same : ∀ j, j < 16*fuel → target.byte (new+j) = source.byte (old+j)) :
    dynamicPrefix target order new fuel = dynamicPrefix source order old fuel := by
  induction fuel generalizing new old with
  | zero => rfl
  | succ fuel ih =>
    have rows := row_window target source order new old (by omega) (by omega)
      (fun j h => same j (by omega))
    have tails := ih (new+16) (old+16) (by omega) (by omega) (by
      intro j hj
      simpa only [Nat.add_assoc, Nat.add_left_comm 16 j] using same (16+j) (by omega))
    simp only [dynamicPrefix, rows, show rowSize (dynamic .elf64) = 16 from rfl, tails]

/-- Complete SAME first-NULL traversal, including bounded-fuel errors, at the moved
DYNAMIC root equals the source traversal after the removed leading row. -/
theorem dynamic_prefix (source : Buffer) (base size : Nat) (fit)
    (p : IsolatedLoad.Placement source (FixedRootRemoval.emit source base size fit) budget)
    (starts : p.oldStart ≤ base) (covered : base+(size-16) ≤ p.oldStart+p.width)
    (backed : base+size ≤ source.size) (enough : 16*fuel ≤ size-16) :
    dynamicPrefix (IsolatedLoad.emit order p) order (p.sink+(base-p.oldStart)) fuel =
      dynamicPrefix source order (base+16) fuel := by
  by_cases zero : fuel = 0
  · subst fuel
    rfl
  have sizeLower : 16 ≤ size := by omega
  apply prefix_window
  · change p.sink+(base-p.oldStart)+16*fuel ≤ p.sink+p.width
    omega
  · omega
  · intro j hj
    exact placed_tail_byte source base size fit p starts covered (by omega)

end ElfDenotation.RelocatedTail
