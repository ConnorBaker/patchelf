import FittingConversion
import EarlyDefault
open Patchelf Patchelf.Elf ClassView StoredNeeded ResolutionCache.Projection
namespace OrdinaryFitting
/-- A traced interpreted read and its source-computed value at a single destination. -/
structure Probe (b : ByteArray) (α : Type) where
  actual : Q α
  result : Except String (α × List Span)
  sound : actual.run b = result

private def bindRun (a : Except String (α × List Span)) (k : α → Except String (β × List Span)) :
    Except String (β × List Span) := do
  let (x,s) ← a
  let (y,t) ← k x
  return (y,s++t)

instance : Monad (Probe b) where
  pure x := ⟨give x,.ok (x,[]),rfl⟩
  bind a k := ⟨thenQ a.actual (fun x => (k x).actual),bindRun a.result (fun x => (k x).result),by
    dsimp [thenQ,bindRun]
    rw [a.sound]
    cases a.result <;> simp [Bind.bind,Except.bind,(k _).sound]⟩

def ask (src : ByteArray) (ws : Words) (valid : Licensed src ws []) (s : Span) :
    Probe (emit src ws) ByteArray :=
  ⟨fetch s,.ok (window src ws s,[s]),by simp [fetch,window_eq valid]⟩

def liftResult (a : Except String α) : Probe b α :=
  ⟨liftE a,a.map (fun x => (x,[])),by cases a <;> rfl⟩

variable {m : Type → Type} [Monad m]
def tablesOf (fetch : Span → m ByteArray) (use : {α : Type} → Except String α → m α) (size : Nat) : m (View × (Nat → Slot → Nat) × (Nat → Slot → Nat)) := do
  let f ← use (identify (← fetch ⟨0,16⟩))
  let hdr ← fetch ⟨0,f.header.size⟩
  use <| need (hdr.size == f.header.size) "truncated ELF header"
  let h := f.field hdr f.header 0
  let table := fun (pos len : Nat) => do
    let span := Span.mk pos len
    use <| need (span.within size) "invalid header table extent"
    fetch span
  let po := h .phoff
  let so := h .shoff
  let programs ← table po (h .phnum*h .phentsize)
  let sections ← table so (h .shnum*h .shentsize)
  let program := fun (fmt : Format) base => fmt.field programs fmt.program (base-po)
  let sectionRow := fun (fmt : Format) base => fmt.field sections fmt.sectionTable (base-so)
  let v ← use (viewTables hdr size program sectionRow)
  return (v,fun i => program f (v.phBase i),fun i => sectionRow f (v.shBase i))

private def optionCase (o : Option α) (yes : α → β) (no : β) : β := match o with | some a => yes a | none => no

open StoredRunpath in
def headOf (fetch : Span → m ByteArray) (use : {α : Type} → Except String α → m α) (size : Nat) : m Header := do
  let (v,program,sectionRow) ← tablesOf fetch use size
  let f := v.format
  let machine ← (do return f.read (← fetch (f.header.locate .machine 0)) 0 (f.header.locate .machine 0).len)
  use <| need (f.wide && !f.msb && v.objType == 3 && machine == 183) "stored RUNPATH requires AArch64 ET_DYN"
  let pi ← use (uniqueIndex v.segments (·.kind == 2) "runtime DYNAMIC")
  let p := program pi
  let table ← use (v.backingWith size program (p .address) (p .fileSize))
  use <| need (table.pos == p .offset) "DYNAMIC file origin differs"
  use <| need (table.len % f.dynamic.size == 0) "partial DYNAMIC record"
  let di ← use <| match uniqueIndex v.sections (fun s => s.kind == 6 && s.addr == p .address && s.file == table)
    "linked DYNAMIC" with
    | .ok i => .ok i
    | .error _ => uniqueIndex v.sections
      (fun s => s.kind == 6 && s.addr == p .address && s.file.pos == table.pos) "linked DYNAMIC"
  optionCase (v.sections[di]?) (fun dyn => do
    use <| need (dyn.file.len % f.dynamic.size == 0 && dyn.file.pos + dyn.file.len ≤ size) "invalid linked DYNAMIC extent"
    optionCase (v.sections[dyn.link]?) (fun pool => pure ⟨v,program,sectionRow,dyn,pool,table⟩)
      (use <| .error "missing linked STRTAB")) (use <| .error "missing linked DYNAMIC")

def headFrom (src : ByteArray) (ws : Words) (valid : Licensed src ws []) :=
  headOf (ask src ws valid) (fun x => liftResult x) src.size

private theorem bind_actual (a : Probe b α) (k : α → Probe b β) :
    (a >>= k).actual = (a.actual >>= fun x => (k x).actual) := rfl
private theorem pure_actual (x : α) : (pure x : Probe b α).actual = pure x := rfl
private theorem ask_actual (valid : Licensed src ws []) (s : Span) :
    (ask src ws valid s).actual = fetch s := rfl
private theorem lift_actual (a : Except String α) : (liftResult (b:=b) a).actual = liftE a := rfl

theorem tables_actual (ok : Licensed src ws []) (n : Nat) :
    (tablesOf (ask src ws ok) (fun x => liftResult x) n).actual = tables n := by
  simp only [tablesOf,tables,bind_actual,pure_actual,lift_actual,ask_actual,guardQ]

private theorem option_actual (o : Option α) (someCase : α → Probe b β) (noCase : Probe b β) :
    (optionCase o someCase noCase).actual =
    (optionCase o (fun a => (someCase a).actual) noCase.actual) := by cases o <;> rfl

private theorem continuation {x : Q α} {k l : α → Q β} (same : ∀ a, k a = l a) :
    (x >>= k) = (x >>= l) := congrArg (fun z => x >>= z) (funext same)

theorem headFrom_actual (valid : Licensed src ws []) :
    (headFrom src ws valid).actual = StoredRunpath.header src.size := by
  simp only [headFrom,headOf,StoredRunpath.header,tables_actual,bind_actual,pure_actual,
    lift_actual,ask_actual,scalar,guardQ,option_actual]
  repeat' (apply continuation; intro)
  unfold optionCase
  split <;> rename_i _ h <;> simp only [h]
  all_goals first | rfl | skip
  apply continuation
  intro
  split <;> rename_i _ h <;> simp only [h] <;> rfl

end OrdinaryFitting
