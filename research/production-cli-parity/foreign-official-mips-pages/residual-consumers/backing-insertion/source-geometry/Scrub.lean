import Patchelf.Elf.ClassPathSlot
open Patchelf.Elf ClassView
namespace Patchelf.Research.Growth
def preflight (v : View) (src : ByteArray) : Except String (Span × List Span) := do
  let f := v.format
  let dyn ← v.section src ".dynamic"
  let pool ← v.section src ".dynstr"
  let syms ← v.section src ".dynsym"
  let rows ← f.rows src dyn.file
  let poolIndex ← uniqueIndex v.sections (· == pool) "MIPS path pool"
  let some (_,index) := rows.find? (fun (k,_) => pathTag k) | throw "missing MIPS path"
  let some old := (StringTable.mk (pool.file.bytes src)).lookup index | throw "invalid MIPS path"
  need (index > 0 && !old.isEmpty && syms.link == poolIndex && dyn.link == poolIndex &&
    rows.all (fun (k,_) => knownPathConsumer (DynTag.decodeU64 k.toUInt64) ||
      [0x70000001,0x70000005,0x70000006,0x7000000a,0x70000011,0x70000012,0x70000013,
       0x70000016,0x70000035].contains k) && !rows.any (fun (k,_) => verdefTag k) &&
    v.sections.all (fun s => s.link != poolIndex || [2,6,11,0x6ffffffe].contains s.kind))
    "uninterpreted MIPS path consumer"
  let mut names := (← refStrings (pool.file.bytes src) rows).toList.filterMap fun (k,n) =>
    if pathTag k then none else some n
  names := ((← mipsPathResidual v src dyn pool).2.map Prod.snd).toList ++ names
  for s in v.sections.filter (fun s => s.link == poolIndex && (s.kind == 2 || s.kind == 11)) do
    names := (← StoredRunpath.names f (s.file.bytes src) (pool.file.bytes src)).toList.filterMap id ++ names
  let mut reads ← mipsFitReads v src dyn pool ⟨pool.file.pos+index,old.size⟩
  for r in MappedPathSet.spellingReads (pool.file.bytes src) names do
    reads := ⟨pool.file.pos+r.pos,r.len⟩ :: reads
  let area : Span := ⟨pool.file.pos+index,old.size⟩
  need (!area.overlaps v.ehdr && !area.overlaps v.pht && !area.overlaps v.sht && v.exclusive area (some pool))
    "MIPS path overlaps protected storage"
  return (area,reads)

def erase (src : ByteArray) (area : Span) (reads : List Span) : Except String ByteArray := do
  let mut out := src
  for i in [area.pos:area.pos+area.len] do
    unless reads.any (·.overlaps ⟨i,1⟩) do out := out.set! i 0
  return out
theorem scrub_requires (v : View) (src : ByteArray) :
    mipsPathSource v src false = (preflight v src >>= fun (area,reads) => erase src area reads) := by
  unfold mipsPathSource preflight erase
  simp only [bind_assoc,pure_bind]
  repeat (apply bind_congr; intro _)
  rename_i dyn pool syms rows pi
  cases found : rows.find? (fun (k,_) => pathTag k) with
  | none => rfl
  | some pair =>
    rcases pair with ⟨k,i⟩
    dsimp only
    cases old : (StringTable.mk (pool.file.bytes src)).lookup i with
    | none => rfl
    | some s =>
      simp only [bind_assoc,pure_bind,Bool.false_eq_true,if_false]
def covered (a : Span) (reads : List Span) :=
  ∀ j : Fin a.len, reads.any (·.overlaps ⟨a.pos+j,1⟩)=true
instance (a : Span) (r : List Span) : Decidable (covered a r) := by unfold covered; infer_instance
private theorem stable (xs : List Nat) (f : Nat → ByteArray → Except String (ForInStep ByteArray)) (b : ByteArray)
    (same : ∀ i∈xs, f i b=.ok (.yield b)) : forIn xs b f=.ok b := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons,same a (by simp)]
    exact ih (fun i h => same i (by simp [h]))
theorem eraseCovered (src : ByteArray) (a : Span) (reads : List Span) (safe : covered a reads) :
    erase src a reads=.ok src := by
  let f := fun (i : Nat) (b : ByteArray) =>
    if reads.any (·.overlaps ⟨i,1⟩) then (pure (.yield b) : Except String (ForInStep ByteArray))
    else pure (.yield (b.set! i 0))
  change (forIn [a.pos:a.pos+a.len] src f >>= pure) = .ok src
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have loop : forIn (List.range' a.pos ([a.pos:a.pos+a.len].size)) src f = .ok src := by
    apply stable
    intro i h
    have member := List.mem_range'.mp h
    obtain ⟨j,hj,eq⟩ := member
    have bound : j < a.len := by simpa [Std.Legacy.Range.size] using hj
    have seen := safe ⟨j,bound⟩
    simp only [Nat.one_mul] at eq
    subst i
    unfold f
    rw [seen]
    rfl
  exact congrArg (fun r : Except String ByteArray => r >>= pure) loop
theorem sourceClean (q : preflight v src=.ok (a,reads)) (safe : covered a reads) :
    mipsPathSource v src false=.ok src := by
  rw [scrub_requires,q]
  exact eraseCovered src a reads safe
end Patchelf.Research.Growth
#print axioms Patchelf.Research.Growth.sourceClean
