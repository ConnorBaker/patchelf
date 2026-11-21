import Shadow
import QAudit
import QueryTrace
open Patchelf.Elf ClassView StoredNeeded
namespace TraceReview
-- The naked Reader/Writer/Except representation can hide an input dependency.
theorem hidden_length : ¬∃ q : Q Nat, ∀ src, q.run src=.ok (src.size,[]) := by
  rintro ⟨q,h⟩
  have original := h ByteArray.empty
  have fresh := q.replay (dst:=ByteArray.empty.push 0) original (by simp)
  rw [h] at fresh
  have n := congrArg Prod.fst (Except.ok.inj fresh)
  exact Nat.succ_ne_zero 0 (show 1=0 from n)
example (s : Span) (src : ByteArray) :
    (fetch s >>= fun _ => (fail "late" : Q Unit)).run src=.error "late" := rfl
example (s : Span) (src : ByteArray) :
    ((fail "first" : Q Unit) >>= fun _ => fetch s).run src=.error "first" := rfl
example (s : Span) (src : ByteArray) :
    (fetch s >>= fun _ => fetch s).run src=.ok (s.bytes src,[s,s]) := rfl
def mainCase (src : ByteArray) : Except String (String × Nat × Nat × List (Nat × Nat) × Bool) := do
  let p ← cacheErasure src
  let out := p.val.output src
  let before := (noRuntimeCache src.size).run src
  let why ← match before with | .error e => pure e | .ok _ => throw "expected old cache"
  let ⟨spans,_⟩ ← cacheTrace src p.val
  let ((),after) ← (noRuntimeCache out.size).run out
  let ((_,r),oldReads) ← (requirements src.size).run src
  let ((_,r'),newReads) ← (requirements out.size).run out
  let changed := oldReads.filter fun s => s.bytes src != s.bytes out
  need (p.val.cells.length==4 && spans==after && oldReads==newReads && r==r' && changed.length==2)
    "unexpected footprint/meaning"
  return (why,spans.length,oldReads.length,changed.map (fun s => (s.pos,s.len)),r==r')
end TraceReview
#print axioms TraceReview.cacheTrace
#print axioms Patchelf.Elf.StoredNeeded.queryLawful
#print axioms Patchelf.Elf.StoredNeeded.bind_read
def main (args : List String) : IO Unit := do
  let .ok row := TraceReview.mainCase (← IO.FS.readBinFile args.head!) | throw (IO.userError "control failed")
  IO.println (repr row)
