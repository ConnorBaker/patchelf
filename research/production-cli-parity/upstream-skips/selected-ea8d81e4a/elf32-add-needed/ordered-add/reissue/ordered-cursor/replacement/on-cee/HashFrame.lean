import EvalFrame
open Patchelf.Elf StoredNeeded ClassView MappedVersym
namespace ReadProjection
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
def hashQ (f : Format) (read : Nat → Nat → Q ByteArray)
    (addr limit : Nat) (bloomWord : Nat := 4) : Q (Nat × Lookup) := do
  let header ← read addr 16
  let buckets := f.read header 0 4
  let first := f.read header 4 4
  let blooms := f.read header 8 4
  if buckets == 0 then return (0, .empty)
  guardQ (blooms > 0 && (blooms &&& (blooms-1)) == 0) "invalid GNU hash bloom extent"
  let bloom ← read (addr+16) (bloomWord*blooms)
  if bloom.data.all (· == 0) then return (0, .empty)
  let start := addr+16+bloomWord*blooms
  let heads ← read start (4*buckets)
  let mut low := limit
  let mut last := 0
  for i in [:buckets] do
    let head := f.read heads (4*i) 4
    guardQ (head == 0 || (first ≤ head && head < limit)) "invalid GNU hash bucket ordinal"
    if head != 0 then low := min low head
    last := max last head
  if last == 0 then return (0, .empty)
  let chains := start+4*buckets
  for i in [last:limit] do
    let word ← read (chains+4*(i-first)) 4
    if (f.read word 0 4).testBit 0 then
      let data ← read (chains+4*(low-first)) (4*(i+1-low))
      return (i+1, .gnu (f.read header 12 4) low bloom heads data)
  fail "unterminated mapped GNU hash chain"


@[simp] theorem eval_ite (s) (p : Prop) [Decidable p] (a b : Q α) :
    eval s (if p then a else b) = if p then eval s a else eval s b := by split <;> rfl
@[simp] theorem eval_option (s) (o : Option β) (a : Q α) (k : β → Q α) :
    eval s (match o with | none => a | some x => k x) = (match o with | none => eval s a | some x => eval s (k x)) := by cases o <;> rfl
private theorem eval_stop (s) (x : Option (Nat × Lookup)) (k : Unit → Q (Nat × Lookup)) (v : Nat × Lookup → Q (Nat × Lookup)) :
    eval s (hashQ.match_1 (fun _ => Q (Nat × Lookup)) x k v) =
    gnuLookup.match_1 (fun _ => Except String (Nat × Lookup)) x (fun u => eval s (k u)) (fun a => eval s (v a)) := by cases x <;> rfl
set_option pp.match false in
theorem eval_hash (s) (f : Format) (read : Nat → Nat → Q ByteArray) (a n w : Nat) :
    eval s (hashQ f read a n w)=gnuLookup f (fun x y => eval s (read x y)) a n w := by
  simp only [hashQ,gnuLookup,eval_bind,eval_ite,eval_range,eval_pure,eval_guard,eval_fail,eval_stop]
  rfl

def runtimeQ (src : ByteArray) (v : View) (ls : List LoadPages) (a n : Nat) : Q ByteArray :=
  match v.runtimeOrigin (some ls) src a n with
  | .ok span => fetch span
  | .error _ => fetch ⟨0,src.size⟩ >>= fun b => liftE (v.runtimeBytes (some ls) b a n)
@[simp] theorem eval_fetch (file) (s : Span) : eval file (fetch s) = .ok (s.bytes file) := rfl
@[simp] theorem eval_runtime (h : file.size=src.size) (v : View) (ls) (a n) :
    eval file (runtimeQ src v ls a n) = v.runtimeBytes (some ls) file a n := by
  have same : v.runtimeOrigin (some ls) file a n=v.runtimeOrigin (some ls) src a n := by simp [View.runtimeOrigin,h,bind,Except.bind]
  unfold runtimeQ
  split
  next t ht => simp [eval_fetch,View.runtimeBytes,same,ht,pure,Except.pure]
  next err ht =>
    have all : (Span.mk 0 src.size).bytes file=file := by simp [Span.bytes,←h]
    rw [eval_bind,eval_fetch]; change eval file (liftE _) = _; rw [eval_lift,all]
def hashSource (src : ByteArray) (ws : Words) (v : View) (ls : List LoadPages) (a limit : Nat) :
    Except String {g : Nat × Lookup // gnuLookup v.format (v.runtimeBytes (some ls) src) a limit=.ok g ∧
      gnuLookup v.format (v.runtimeBytes (some ls) (emit src ws)) a limit=.ok g} := do
  let q := hashQ v.format (runtimeQ src v ls) a limit 4
  let ⟨(g,ss),rd⟩ ← marked (q.run src)
  let lic ← (if h : Licensed src ws ss then pure (PLift.up h) else throw "writes conflict with GNU lookup reads")
  let replay := q.replay rd (fun _ h => emit_read lic.down h)
  have same (file : ByteArray) (len : file.size=src.size) :
      eval file q=gnuLookup v.format (v.runtimeBytes (some ls) file) a limit := by
    simp [q,eval_hash,eval_runtime len]
  return ⟨g,by rw [←same _ rfl]; simp [eval,rd,Functor.map,Except.map],
    by rw [←same _ emit_size]; simp [eval,replay,Functor.map,Except.map]⟩
end ReadProjection
#print axioms ReadProjection.hashSource
