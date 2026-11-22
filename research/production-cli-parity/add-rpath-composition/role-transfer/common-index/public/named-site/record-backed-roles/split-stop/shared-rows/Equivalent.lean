import Patchelf.Elf.ClassPlacement
open Patchelf Elf ClassView
namespace Comparison
private def historical (read : Nat → Except String (Slot → Nat)) (finish : Array (Nat × Nat) → Except String (Array (Nat × Nat)))
    (fuel i : Nat) (initial : Array (Nat × Nat)) : Except String (Array (Nat × Nat)) := do
  let mut rows := initial
  for j in List.range' i fuel do
    let row ← read j
    let tag := row .tag
    if tag == 0 then return rows
    rows := rows.push (tag,row .value)
  finish rows

private theorem agrees (read finish fuel i initial) :
    historical read finish fuel i initial = stoppedRows read finish fuel i initial := by
  induction fuel generalizing i initial with
  | zero => simp [historical, stoppedRows, bind, Except.bind, pure, Except.pure]
  | succ fuel ih =>
    cases e : read i with
    | error err => simp [historical,stoppedRows,List.range'_succ,List.forIn_cons,e,bind,Except.bind]
    | ok row =>
      by_cases z : row .tag = 0
      · simp [historical,stoppedRows,List.range'_succ,List.forIn_cons,e,z,bind,Except.bind,pure,Except.pure]
      · simpa [historical,stoppedRows,List.range'_succ,List.forIn_cons,e,z,bind,Except.bind,pure,Except.pure] using ih (i+1) (initial.push (row .tag,row .value))

def frozenRows (f : Format) (bs : ByteArray) (span : Span) (requireTerminator := true) : Except String (Array (Nat × Nat)) := do
  let schema := f.dynamic
  let stride := schema.size
  let mut rows := #[]
  unless span.within bs.size && (!requireTerminator || span.len % stride == 0) do throw "invalid dynamic extent"
  for i in [:span.len / stride] do
    let row := f.field bs schema (span.pos + i*stride)
    let tag := row .tag
    if tag == 0 then return rows
    rows := rows.push (tag,row .value)
  if requireTerminator then throw "unterminated dynamic table" else return rows

def frozenRuntime (v : View) (bs : ByteArray) (addr length : Nat)
    (world : Option (List LoadPages) := none) :
    Except String (Array (Nat × Nat)) := do
  let f := v.format
  let stride := f.dynamic.size
  let count := length / stride
  -- The usual single mapping permits the existing dense record interpreter.
  if let .ok area := v.runtimeOrigin world bs addr (count*stride) then return ← frozenRows f bs area
  let mut rows := #[]
  for i in [:count] do
    let cell ← v.runtimeBytes world bs (addr+i*stride) stride
    let row := f.field cell f.dynamic 0
    let tag := row .tag
    if tag == 0 then return rows
    rows := rows.push (tag,row .value)
  throw "unterminated runtime DYNAMIC"


theorem dense_all (f : Format) (bs : ByteArray) (span : Span) (req : Bool) :
    frozenRows f bs span req = f.rows bs span req := by
  unfold frozenRows Format.rows
  simp only [← agrees,historical,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Nat.sub_zero,Nat.div_one]
  rfl

theorem runtime_all (v : View) (bs : ByteArray) (a n : Nat) (world : Option (List LoadPages)) :
    frozenRuntime v bs a n world = v.activeRuntimeRows bs a n world := by
  unfold frozenRuntime View.activeRuntimeRows
  dsimp only
  cases h : v.runtimeOrigin world bs a (n/v.format.dynamic.size*v.format.dynamic.size) with
  | ok area => simp only [dense_all]
  | error _ =>
    simp only [← agrees,historical,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Nat.sub_zero,Nat.div_one]
    simp only [bind_assoc,pure_bind,Nat.add_one_sub_one]
end Comparison
#print axioms Comparison.runtime_all
