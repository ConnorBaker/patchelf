import DebugUseful
namespace Patchelf.Elf.ClassView.DebugProof
theorem firstWord (f : Format) (placed : f.placeRow src table rows none 21 0 old = .ok ws) :
    ∃ word, f.stringWord src table.pos 21 0 = .ok word ∧ word ∈ ws := by
  unfold Format.placeRow at placed
  generalize f.checkSpare src table rows.size = spare at placed
  cases spare with
  | error e => contradiction
  | ok u =>
    simp only [bind,Except.bind] at placed
    split at placed
    · contradiction
    · split at placed
      · contradiction
      · rename_i z hz
        simp [pure,Except.pure] at hz
        subst z
        simp [pure,Except.pure] at placed
        cases h : f.stringWord src table.pos 21 0 with
        | error _ => simp [h] at placed
        | ok w =>
          simp [h] at placed
          exact ⟨w,rfl,placed ▸ List.mem_cons_self⟩
def encoded (msb : Bool) : ByteArray :=
  if msb then ⟨#[0,0,0,21,0,0,0,0]⟩ else ⟨#[21,0,0,0,0,0,0,0]⟩

set_option cbv.warning false in
theorem encodedWord {a b c d e f g h : UInt8} (msb : Bool)
    (original : (Span.mk pos 8).bytes src = ⟨#[a,b,c,d,e,f,g,h]⟩) :
    (Format.mk false msb).stringWord src pos 21 0 = .ok (⟨pos,8⟩,encoded msb) := by
  unfold Format.stringWord
  change (do
    let bytes ← (Format.mk false msb).put ((Span.mk pos 8).bytes src) _ 0 .tag 21
    return (Span.mk pos 8,← (Format.mk false msb).put bytes _ 0 .value 0)) = _
  rw [original]
  cases msb <;> cbv

theorem emittedDebug {a b c d e f g h : UInt8} {msb : Bool}
    (placed : (Format.mk false msb).placeRow src table rows none 21 0 [] = .ok ws)
    (source : (Span.mk table.pos 8).bytes src = ⟨#[a,b,c,d,e,f,g,h]⟩)
    (licensed : StoredNeeded.Licensed src ws reads) :
    let bytes := (Span.mk table.pos 8).bytes (StoredNeeded.emit src ws)
    let fmt := Format.mk false msb
    (fmt.field bytes fmt.dynamic 0 .tag, fmt.field bytes fmt.dynamic 0 .value) = (21,0) := by
  obtain ⟨word,hw,mem⟩ := firstWord _ placed
  rw [encodedWord msb source] at hw
  cases hw
  dsimp only
  rw [DynamicRows.written licensed mem]
  cases msb <;> decide +kernel

#print axioms encodedWord
#print axioms emittedDebug
#print axioms firstWord
end Patchelf.Elf.ClassView.DebugProof
