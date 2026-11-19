import RuntimeRemovalProof
import PoolPrefixTransport
namespace ElfDenotation.RuntimePoolText
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles
open RuntimeTrailingRemoval

def write (source : Buffer) (position : Nat) (text : RoleCore.Text)
    (fits : position + (text.val.length+1) ≤ source.size) : Buffer :=
  (⟨position⟩ : Span (text.val.length+1)).update source fits
    (fun i => (text.val ++ [0])[i.val]'(by simp))

@[simp] theorem write_size : (write source position text fits).size = source.size := rfl

theorem write_frame (i : Nat) (outside : i < position ∨ position+text.val.length+1 ≤ i) :
    (write source position text fits).byte i = source.byte i := by
  by_cases bound : i < source.size
  · simp [write,Span.update,Buffer.byte,bound,Span.field,Field.putBytes,
      show ¬(position ≤ i ∧ i < position+(text.val.length+1)) by omega]
  · simp [Buffer.byte,bound]

private theorem attached {α : Type} (result : Except String α) (value : α)
    (same : result = .ok value) : MonadAttach.attach result = .ok ⟨value,same⟩ := by
  cases same; rfl

theorem text_complete (source : Buffer) (base size index : Nat) (text : RoleCore.Text)
    (read : ((cstringAt base size index).run source).value = .ok text.val) :
    RoleCore.readText source base size index = .ok text := by
  unfold RoleCore.readText
  rw [attached _ _ read]
  rfl

theorem read_written (source : Buffer) (base size index : Nat) (text : RoleCore.Text)
    (inside : index < size) (capacity : text.val.length < size-index)
    (poolFits : base+size ≤ source.size) :
    RoleCore.readText (write source (base+index) text (by omega)) base size index = .ok text := by
  let target := write source (base+index) text (by omega)
  let field : Field target.size (size-index) := ⟨base+index,by simp [target]; omega⟩
  have initial : text.val++[0] <+: field.byteList target.bytes := by
    apply List.prefix_iff_getElem.mpr
    refine ⟨by simp [Field.byteList]; omega,?_⟩
    intro i bound
    have ib : i < text.val.length+1 := by simpa using bound
    have inSource : base+index+i < source.size := by omega
    simp [Field.byteList,Field.getBytes,Field.index,field,target,write,Span.update,
      Span.field,Field.putBytes,show base+index ≤ base+index+i by omega,
      show base+index+i < base+index+(text.val.length+1) by omega]
  obtain ⟨suffix,whole⟩ := initial
  have eq : field.cstring target.bytes = text.val := by
    unfold Field.cstring
    rw [← whole]
    simpa [List.append_assoc] using
      cstringBytes_payload_nul text.val suffix text.property
  apply text_complete
  rw [cstringAt_field target base size index field rfl inside (by rw [eq]; exact capacity),eq]

/-- Only the successful CString's actual characters and first NUL are retained.
    This includes suffix references and nonzero references to an empty string. -/
theorem readText_preserved (source : Buffer) (base size index position : Nat)
    (old fresh : RoleCore.Text) (fits : position+(fresh.val.length+1) ≤ source.size)
    (poolFits : base+size ≤ source.size)
    (read : RoleCore.readText source base size index = .ok old)
    (apart : Apart (base+index) (old.val.length+1) position (fresh.val.length+1)) :
    RoleCore.readText (write source position fresh fits) base size index = .ok old := by
  have observed := RoleCore.readText_observed read
  obtain ⟨field,offset,inside,eq,capacity⟩ := cstringAt_success source base size index old.val observed
  apply text_complete
  apply CStringLocalFrame.cstringAt_prefix_transport source _ base size index base size index old.val
    observed inside capacity (by simpa using poolFits)
  intro i
  apply write_frame
  have := i.isLt
  rcases apart with left | right <;> omega
end ElfDenotation.RuntimePoolText
