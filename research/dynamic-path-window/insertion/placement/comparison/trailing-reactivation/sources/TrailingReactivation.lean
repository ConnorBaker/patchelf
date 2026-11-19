import StrippedRemovalSource
import SharedPoolReadback
namespace ElfDenotation.TrailingReactivation
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore UsefulConstruction ScheduleAudit ScheduleMaterialization TrailingPathRemoval

/-- Fill the currently reachable last slot; keep its residual and the following terminator. -/
def fill (file : Buffer) (order : ByteOrder) (off : Nat) (row : NameOnly.RuntimeCore.Dynamic)
    (fit : off+16 ≤ file.size) : Buffer :=
  eagerBuffer [(⟨16,⟨off,fit⟩,(Schema.interpret order (dynamic .elf64)).symm row⟩ : Assignment file.size)] file.bytes

def activate (file : Buffer) (mode : RequestedEffects.PathMode) (text : Text) : Except String Buffer := do
  let (order,h) ← runtimeHeader file
  let programs ← readPrograms file order h
  let kept ← readDynamic file order programs
  require (kept.all fun r => r.1.val != 15 && r.1.val != 29) "a path is already present"
  let [dynamicProgram] := programs.filter (fun p => p.kind.val == 2) | throw "expected one PT_DYNAMIC"
  let off := dynamicProgram.offset.val+kept.length*16
  require ((kept.length+2)*16 ≤ dynamicProgram.fileSize.val) "no following complete DYNAMIC slot"
  let first ← ((Schema.readRow order (dynamic .elf64) off).run file).value
  let next ← ((Schema.readRow order (dynamic .elf64) (off+16)).run file).value
  require (first.1.val == 0 && next.1.val == 0) "two consecutive terminators required"
  let address ← required kept 5
  let size ← required kept 10
  let pool ← mapExtent file programs address size
  let name ← readText file pool.offset pool.size first.2.1.val
  require (name == text) "residual string differs from requested path"
  if fit : off+16 ≤ file.size then
    let tag : Fin (256^8) := ⟨mode.tag,by cases mode <;> decide⟩
    return fill file order off (tag,first.2) fit
  else throw "row exceeds file"

private theorem buffer_ext {a b : Buffer} (sz : a.size = b.size) (same : ∀ i, a.byte i = b.byte i) : a=b := by
  obtain ⟨n,l⟩ := a
  obtain ⟨m,r⟩ := b
  cases sz
  congr
  funext i
  simpa [Buffer.byte,i.isLt] using same i.val

theorem fill_undo (read : ((Schema.readRow order (dynamic .elf64) off).run src).value = .ok last)
    (fit : off+16 ≤ src.size) :
    fill (emit src order off last fit) order off last (by simpa using fit) = src := by
  let removed := emit src order off last fit
  let restored := fill removed order off last (by simpa [removed] using fit)
  have readBack : ((Schema.readRow order (dynamic .elf64) off).run restored).value = .ok last := by
    apply rowDemand_readback_compatible order (dynamic .elf64) off last
      (⟨16,⟨off,by simpa [removed] using fit⟩,(Schema.interpret order (dynamic .elf64)).symm last⟩ : Assignment removed.size)
    · simp only [rowDemand,wireDemand,show rowSize (dynamic .elf64) = 16 from rfl,dite_eq_left (by simpa [removed] using fit : off+16 ≤ removed.size)]
      rfl
    · simp
    · simp
  apply buffer_ext
  · simp [fill,eagerBuffer_eq]
  intro i
  by_cases within : off ≤ i ∧ i < off+16
  · let j : Fin 16 := ⟨i-off,by omega⟩
    have pos : off+j.val=i := by dsimp [j]; omega
    have a := (source_row_wire restored order (dynamic .elf64) off last readBack).2 j
    have b := (source_row_wire src order (dynamic .elf64) off last read).2 j
    rw [pos] at a b
    exact a.symm.trans b
  · have outside : i < off ∨ off+16 ≤ i := by omega
    have eq : restored.byte i = removed.byte i := by
      by_cases bound : i < removed.size
      · unfold restored fill
        rw [eagerBuffer_eq]
        simp [Buffer.byte,bound,applyAssignments,Assignment.apply,Field.putBytes,within]
      · simp [restored,fill,eagerBuffer_eq,Buffer.byte,bound]
    exact eq.trans (emit_frame i outside)

end ElfDenotation.TrailingReactivation
