import Editor.DynamicPrefixProof
open Editor Editor.Dynamic Editor.Header
namespace StoppedComparison

private def original (f : Format) (bytes : ByteArray) : Nat → Nat → List WordRow → Except String (List WordRow)
  | 0, _, _ => .error "unterminated DYNAMIC"
  | n+1, i, acc => do
    let r ← cellAt f bytes i
    if r.1 == 0 then return (r::acc).reverse
    original f bytes n (i+1) (r::acc)

theorem equal (f : Format) (bytes : ByteArray) (n i : Nat) (acc : List WordRow) :
    scanWords f bytes n i acc = original f bytes n i acc := by
  induction n generalizing i acc with
  | zero => first | apply orderedZero | apply rangeZero | rfl
  | succ n ih =>
    first | rw [orderedSucc,original] | rw [rangeSucc,original] | rw [scanWords,original]
    cases h : cellAt f bytes i with
    | error _ => rfl
    | ok r =>
      by_cases stop : r.1 = 0 <;> simp [stop,bind,Except.bind,ih]

theorem publicReader (f : Format) (bytes : ByteArray) :
    wordsIn f bytes =
      (if bytes.size % (2*f.width) == 0 then original f bytes (bytes.size/(2*f.width)) 0 []
       else .error "invalid DYNAMIC extent") := by
  unfold wordsIn
  dsimp only
  cases h : (bytes.size % (2*f.width) == 0)
  · rfl
  · exact equal _ _ _ _ _

private def le32 : Format := ⟨false,false⟩
private def stop : ByteArray := ⟨#[0,0,0,0,133,0,0,0]⟩
private def active : ByteArray := ⟨#[1,0,0,0,12,0,0,0]⟩

private def obs : Except String (List WordRow) → Sum String (List WordRow)
  | .error e => .inl e
  | .ok rs => .inr rs

#guard obs (scanWords le32 stop 2 0 []) == .inr [(0,133)]
#guard obs (scanWords le32 (active ++ ⟨#[0,0,0,0]⟩) 2 0 []) == .inl "truncated ELF field"
#guard obs (wordsIn le32 active) == .inl "unterminated DYNAMIC"
#guard obs (wordsIn le32 (stop ++ ⟨#[0]⟩)) == .inl "invalid DYNAMIC extent"

end StoppedComparison
