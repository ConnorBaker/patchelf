import CheckedRepair
import FinishReadback
import StringRolesCapture
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.Elf.NeededReplacement
namespace VersionWord

private theorem beq_bytes {a b : ByteArray} (eq : (a == b) = true) : a = b := by
  cases a with | mk x =>
    cases b with | mk y =>
      exact congrArg ByteArray.mk (eq_of_beq (α := Array UInt8) eq)

private def changed_word (bs : ByteArray) (ws : Words) :
    Except String (PLift ((emit bs ws == bs) = false)) := do
  if lic : Licensed bs ws [] then
    if diff : ∃ w ∈ ws, w.1.bytes bs ≠ w.2 then
      return ⟨by
        obtain ⟨w,mem,distinct⟩ := diff
        cases eq : emit bs ws == bs with
        | false => rfl
        | true => exact False.elim ((changed lic mem distinct) (beq_bytes eq))⟩
  throw "no changed licensed provider word"

private def refused (r : Except String Unit) : Except String {e // r = .error e} :=
  match r with | .error e => pure ⟨e,rfl⟩ | .ok () => .error "candidate already has the requested observations"

structure PreparedFinish (src candidate : ByteArray) (pairs : List Names) where
  words : Words
  repair : MappedRequirements.repair src candidate pairs = .ok (emit candidate words)
  checked : MappedRequirements.check src (emit candidate words) pairs = .ok ()
  finish : retainForeignOperands src (emit candidate words) = .ok () →
    finishForeign src candidate pairs = .ok (emit candidate words)

/-- The source and candidate are the two input arrays of finishForeign.
    The proposed final array is never supplied to a reader in this qualifier. -/
def prepareFinish (src candidate : ByteArray) (pairs : List Names) (name : ByteArray) :
    Except String (PreparedFinish src candidate pairs) := do
  let r ← checkRepair src candidate pairs name
  let ⟨sv,sh⟩ ← marked (view src)
  let ⟨cv,_,vh,kept⟩ ← captureStringRoles candidate r.words
  let ⟨ss,strings⟩ ← marked (sv.stringRoles src)
  let ⟨ds,after⟩ ← marked (cv.stringRoles candidate)
  let ⟨_,oldCheck⟩ ← refused (checkForeignNames src candidate pairs)
  let ⟨_,linkedRead⟩ ← marked (interpret candidate)
  let ⟨linked⟩ ← linkedPermit candidate r.words
  let ⟨changed⟩ ← changed_word candidate r.words
  if ok : sv.linuxI386 src = true ∧
      (ds == ss.map (fun rs => rs.map (fun (t,n) => (t,if t == 1 then (pairs.reverse.lookup n).getD n else n)))) = true then
    let names := final_names sh ok.1 strings vh (kept.trans after) ok.2 r.check
    return ⟨r.words,r.repair,r.check,fun operands => finish_repair oldCheck r.repair changed linkedRead linked operands names⟩
  throw "source dependency strings disagree with the requested replacement"

end VersionWord
