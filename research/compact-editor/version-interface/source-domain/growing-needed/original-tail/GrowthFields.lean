import TailGrowth
import VersionFields
import Editor.DynamicPrefixProof
open Editor Header Dynamic FileReading
open private Image Image.ss Image.ps Image.metadata Image.load Image.strtab Image.pointer Image.length Image.dynamic image Row.operand Row.tag from Editor.Dynamic
namespace TailGrowth

/-- A whole stored field has its assigned value if all later stores miss it.
Earlier stores may overlap it. -/
theorem finalAssignment (src raw : ByteArray) (before after : Writes) (p : Nat)
    (bound : p+raw.size ≤ src.size)
    (apart : ∀ w ∈ after, w.1+w.2.size ≤ p ∨ p+raw.size ≤ w.1) :
    (Area.mk p raw.size).bytes (emit src (before++(p,raw)::after)) = raw := by
  let a : Area := ⟨p,raw.size⟩
  let mid := emit src before
  have inside : a.stop ≤ mid.size := Nat.le_trans bound (Fit.emit_grows src before)
  let put := emit mid [(p,raw)]
  have hold : preserves put [a] after = true := by
    simp only [preserves,List.all_eq_true]
    intro w hw b hb
    simp only [List.mem_singleton] at hb; subst b
    have sep := apart w hw
    rcases w with ⟨q,x⟩
    have endBefore : min (q+x.size) (p+raw.size) ≤ max q p := by rcases sep with h|h <;> dsimp at h <;> omega
    change (decide (max q p ≥ min (q+x.size) (p+raw.size)) || _) = true
    simp [endBefore]
  have framed := OldStorage.emit_keeps put after [a] a hold (by simp) (Nat.le_trans inside (Fit.emit_grows mid _))
  change a.bytes (emit src (before++(p,raw)::after)) = raw
  rw [show emit src (before++(p,raw)::after) = emit put after from by simp [emit,put,mid,List.foldl_append], framed]
  rw [Fit.window mid [(p,raw)] a inside]
  apply ByteArray.ext; apply Array.ext
  · simp [Fit.projected,a]
  · intro j hj hj'
    change j < raw.size at hj'
    simp [Fit.projected,Fit.paint,a,ByteArray.getElem_eq_getElem_data]

def fieldAt (src : ByteArray) (ws : Writes) (p : Nat) (raw : ByteArray) :
    Option (PLift ((Area.mk p raw.size).bytes (emit src ws) = raw)) := do
  let i := ws.findIdx (fun w => w.1 == p && w.2 == raw)
  let before := ws.take i; let rest := ws.drop (i+1)
  let ⟨shape,room,apart⟩ ← verified (ws = before++(p,raw)::rest ∧ p+raw.size ≤ src.size ∧
    ∀ w ∈ rest, w.1+w.2.size ≤ p ∨ p+raw.size ≤ w.1)
  return ⟨shape ▸ finalAssignment src raw before rest p room apart⟩

/-- A retained word stays at its source bytes even without a write to its offset. -/
def keptOrAssigned (src : ByteArray) (ws : Writes) (p : Nat) (raw : ByteArray) :
    Option (PLift ((Area.mk p raw.size).bytes (emit src ws) = raw)) :=
  (fieldAt src ws p raw).orElse fun _ => do
    let a : Area := ⟨p,raw.size⟩
    let ⟨room,keep,was⟩ ← verified (a.stop ≤ src.size ∧ preserves src [a] ws = true ∧ a.bytes src = raw)
    return ⟨(OldStorage.emit_keeps src ws [a] a keep (by simp) room).trans was⟩

/-- Interpret a DYNAMIC cell at its original tag location. The original
tag bytes survive; the operand is the typed word written by the plan. -/
def rootCell (src : ByteArray) (ws : Writes) (f : Format) (pos tag val : Nat) :
    Option (PLift (cellAt f ((Area.mk pos (2*f.width)).bytes (emit src ws)) 0 = .ok (tag,val))) := do
  let a : Area := ⟨pos,f.width⟩
  let ⟨room,keep,old,fits⟩ ← verified (a.stop ≤ src.size ∧ preserves src [a] ws = true ∧
    a.bytes src = f.encode tag f.width ∧ tag < 2^32 ∧ val < 256^f.width)
  let ⟨assigned⟩ ← keptOrAssigned src ws (pos+f.width) (f.encode val f.width)
  have tagIs := (OldStorage.emit_keeps src ws [a] a keep (by simp) room).trans old
  have join (b : ByteArray) : a.bytes b ++ (Area.mk (pos+f.width) f.width).bytes b = (Area.mk pos (2*f.width)).bytes b := by
    simp [Area.bytes,Area.stop,a,ByteArray.extract_append_extract,Nat.mul_comm 2, Nat.mul_two,Nat.add_assoc]
  return ⟨by rw [encode_size] at assigned; rw [← join,tagIs,assigned]; exact wireFits f tag val fits.1 fits.2⟩
end TailGrowth
