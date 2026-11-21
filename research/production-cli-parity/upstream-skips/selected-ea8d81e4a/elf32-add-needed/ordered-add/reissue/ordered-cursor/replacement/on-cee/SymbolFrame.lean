import HashFrame
import Patchelf.Elf.SourceInsertion.Frame
open Patchelf.Elf StoredNeeded ClassView MappedVersym
namespace ReadProjection
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
@[simp] theorem eval_array (s) (l : Array α) (z : β) (k : α → β → Q (ForInStep β)) :
    eval s (forIn l z k) = forIn l z (fun x b => eval s (k x b)) := by
  rw [←Array.forIn_toList,←Array.forIn_toList,eval_list]

def fieldQ (src : ByteArray) (f : Format) (sc : Schema) (base : Nat) (key : Slot) : Q Nat :=
  if base+sc.size≤src.size then fetch ⟨base,sc.size⟩ >>= fun b => pure (f.field b sc 0 key)
  else fetch ⟨0,src.size⟩ >>= fun b => pure (f.field b sc base key)

@[simp] theorem eval_field (len : file.size=src.size) (f : Format) (sc : Schema) (base : Nat) (slot : Slot) :
    eval file (fieldQ src f sc base slot)=.ok (f.field file sc base slot) := by
  unfold fieldQ
  split
  next good =>
    rw [eval_bind,eval_fetch]; change Except.ok _ = _
    exact congrArg Except.ok (Format.field_bytes f file sc base (by omega) slot)
  next _ =>
    have all : (Span.mk 0 src.size).bytes file=file := by simp [Span.bytes,←len]
    rw [eval_bind,eval_fetch]; change Except.ok _ = _; rw [all]

def symbolQ (v : View) (src : ByteArray) (layers : List LoadPages) (dyn : Nat)
    (rows : Array (Nat × Nat)) (poolBytes : ByteArray) (demands : Array Nat) : Q Role := do
  let tag := 0x6ffffff0
  let select := fun tag => liftE (dynamicValue rows tag "versioned symbol table coordinate" "missing versioned symbol coordinate")
  let f := v.format
  let read := runtimeQ src v layers
  let hasVersions := rows.any (·.1 == tag)
  let hasGNU := rows.any (·.1 == 0x6ffffef5)
  let hasSysV := rows.any (·.1 == 4)
  let limit := src.size / f.symbol.size
  let mut declared := 0
  let mut exports := (0, Lookup.empty)
  if hasSysV && (!hasGNU || hasVersions) then
    let addr ← select 4
    let header ← read addr 8
    declared := f.read header 4 4
    unless hasGNU do exports ← fail "requires GNU lookup"
  if hasGNU then exports ← hashQ f read (← select 0x6ffffef5) limit
  let mut count := demands.foldl max exports.1
  if !hasVersions && count == 0 then return ⟨exports.2, .empty, #[], #[], none⟩
  let syms ← select 6
  let stride ← select 11
  guardQ (stride == f.symbol.size) "invalid runtime symbol stride"
  if hasVersions then
    count := max count declared
    let associated := v.sections.zipIdx.filter fun (s,_) => s.kind == 11 && s.addr == syms
    guardQ (hasSysV || hasGNU || !associated.isEmpty) "no declared symbol count for VERSYM"
    for (sym,si) in associated do
      let width ← fieldQ src f f.sectionTable (v.shBase si) .entrySize
      guardQ (sym.file.within src.size && sym.file.len%stride == 0 &&
        width == stride) "invalid declared symbol extent"
      count := max count (sym.file.len/stride)
  guardQ (count*stride ≤ src.size) "invalid versioned symbol count"
  let data ← read syms (count*stride)
  let pool := StringTable.mk poolBytes
  let mut names := #[]
  let mut objects := #[]
  let mut visited : Std.HashMap (Nat × Nat) Unit := {}
  let mut budget := src.size
  for i in [:count] do
    let field := f.field data f.symbol (i*stride)
    let off := field .name
    let some name := pool.lookup off | fail "invalid dynamic symbol name"
    names := names.push (if off == 0 && name.isEmpty then none else some name)
    let size := field .fileSize
    if field .info % 16 == 1 && field .link != 0 && size != 0 then
      let va := field .value
      guardQ (field .link < 0xff00 && va+size ≤ 2^32) "unsupported mapped dynamic object extent"
      unless visited.contains (va,size) do
        guardQ (size ≤ budget) "mapped dynamic object reads exceed file-size budget"
        objects := objects.push (⟨va,size⟩, ← read va size)
        visited := visited.insert (va,size) ()
        budget := budget-size
  unless hasVersions do return ⟨exports.2, data, names, objects, none⟩
  let ix ← liftE (uniqueIndex rows (·.1 == tag) "DT_VERSYM")
  let ptr := f.dynamic.locate .value (dyn + ix*f.dynamic.size)
  let word ← liftE (v.runtimeOrigin (some layers) src ptr.pos ptr.len)
  let addr ← select tag
  guardQ (addr%2 == 0) "unaligned runtime VERSYM"
  return ⟨exports.2, data, names, objects, some (word, ← read addr (count*2))⟩


private theorem eval_name (s : ByteArray) (o : Option ByteArray) (k : ByteArray → Q α) (l : Option ByteArray → Q α) :
    eval s (symbolQ.match_3 (fun _ => Q α) o k l) =
      observeRows.match_3 (fun _ => Except String α) o (fun x => eval s (k x)) (fun x => eval s (l x)) := by
  cases o <;> rfl
private theorem okBind (x : α) (k : α → Except String β) : (Except.ok x >>= k) = k x := rfl
set_option pp.match false in
theorem eval_symbol (v : View) (src file : ByteArray) (ls) (dyn) (rs) (pool) (d : Array Nat)
    (length : file.size=src.size) (gnu : rs.any (·.1 == 0x6ffffef5)=true)
    (vers : rs.any (·.1 == 0x6ffffff0)=true)
    (dem : v.observeRelocationRows file (some ls) rs (fun fmt _ t _ => demandedCount fmt t)=.ok d) :
    eval file (symbolQ v src ls dyn rs pool d) = observeRows v file ls dyn rs pool := by
  have origin (a n) : v.runtimeOrigin (some ls) file a n=v.runtimeOrigin (some ls) src a n := by
    simp [View.runtimeOrigin,length,bind,Except.bind]
  simp only [symbolQ,observeRows,gnu,vers,eval_name,eval_field length,length,origin,dem,eval_bind,eval_ite,eval_range,eval_array,
    eval_hash,eval_runtime length,eval_pure,eval_guard,eval_fail,eval_lift,Bool.not_true,Bool.false_or,
    Bool.true_or,Bool.or_true,if_false,if_true,reduceCtorEq,pure_bind,okBind]
  rfl
end ReadProjection
