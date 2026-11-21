import Scrub
open Patchelf Elf ClassView
set_option linter.unusedSimpArgs false
namespace Patchelf.Research.Growth.Legacy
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


private def beforeTag (k : Nat) :=
  knownPathConsumer (DynTag.decodeU64 k.toUInt64) ||
    [0x70000001,0x70000005,0x70000006,0x7000000a,0x70000011,0x70000012,0x70000013,0x70000016,0x70000035].contains k
private def afterTag (k : Nat) :=
  knownPathConsumer (DynTag.decodeU64 k.toUInt64) || mipsGrowthNameTag k ||
    [0x70000001,0x70000005,0x70000006,0x7000000a,0x70000011,0x70000012,0x70000013,0x70000016,0x70000035].contains k
private theorem gate (rs : Array (Nat × Nat)) (off : ∀r∈rs,mipsGrowthNameTag r.1=false) :
    rs.all (fun (k,_) => afterTag k)=rs.all (fun (k,_) => beforeTag k) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Array.all_eq_true_iff_forall_mem]
  constructor <;> intro h r hr <;> have eq := h r hr <;> rcases r with ⟨k,i⟩ <;>
    simpa [beforeTag,afterTag,off (k,i) hr] using eq

private theorem sameLoop (xs : Array α) (a : β) (f : α → β → Except String (ForInStep β))
    (each : ∀r∈xs,f r a=.ok (.yield a)) : forIn xs a f=.ok a := by
  rw [←Array.forIn_toList]
  have h : ∀ l : List α, (∀r∈l,f r a=.ok (.yield a)) → forIn l a f=.ok a := by
    intro l; induction l with
    | nil => intro; rfl
    | cons hd tl ih =>
      intro all
      rw [List.forIn_cons,all hd (by simp)]
      exact ih (fun r hr => all r (by simp [hr]))
  exact h _ (fun r hr => each r (by simpa using hr))

theorem unchanged (v : View) (src : ByteArray) (dyn : ClassView.Section) (rs : Array (Nat × Nat))
    (h : v.section src ".dynamic"=.ok dyn) (hr : v.format.rows src dyn.file=.ok rs)
    (off : ∀r∈rs,mipsGrowthNameTag r.1=false) :
    mipsGrowthProtection v src=preflight v src := by
  unfold mipsGrowthProtection preflight
  have okBind {α β : Type} (x : α) (f : α→Except String β) : (Except.ok x >>= f)=f x := rfl
  simp only [h,hr,okBind]
  repeat (apply bind_congr; intro _)
  rename_i pool syms idx
  cases q : rs.find? (fun r => pathTag r.1) with
  | none => rfl
  | some pair =>
    obtain ⟨k,i⟩ := pair
    dsimp only
    cases n : (StringTable.mk (pool.file.bytes src)).lookup i with
    | none => rfl
    | some name =>
      have g := gate rs off
      unfold beforeTag afterTag at g
      rw [g]
      simp only [pure_bind]
      repeat (apply bind_congr; intro _)
      rename_i reads
      rw [sameLoop rs reads]
      · rfl
      · intro r mem
        simp [off r mem,pure,Except.pure]

private theorem peel {x : Except String α} {f : α → Except String β}
    (h : (x >>= f)=.ok b) : ∃ a, x=.ok a ∧ f a=.ok b := by
  cases x with | error => contradiction | ok a => exact ⟨a,rfl,h⟩

def omitted := [0x6ffffefa,0x6ffffefb,0x6ffffefc,0x7ffffffd,0x7fffffff]
private theorem excluded : omitted.all (fun k => !beforeTag k)=true := by decide
theorem originalRows {src : ByteArray} {v : View} (read : preflight v src=.ok plan) :
    ∃ d rs, v.section src ".dynamic"=.ok d ∧ v.format.rows src d.file=.ok rs ∧ ∀ r∈rs,r.1∉omitted := by
  unfold preflight at read
  obtain ⟨dyn,dy,h⟩ := peel read
  obtain ⟨_,_,h⟩ := peel h
  obtain ⟨_,_,h⟩ := peel h
  obtain ⟨rows,hr,h⟩ := peel h
  obtain ⟨_,_,h⟩ := peel h
  split at h <;> try contradiction
  split at h <;> try contradiction
  obtain ⟨_,gate,_⟩ := peel h
  have needTrue {b : Bool} {msg : String} {u : Unit} (h : need b msg=.ok u) : b=true := by
    cases b <;> first | rfl | contradiction
  have passed := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (needTrue gate)).1).1
  have tags : rows.all (fun (k,_) => beforeTag k)=true := (Bool.and_eq_true_iff.mp passed).2
  refine ⟨dyn,rows,dy,hr,?_⟩
  intro r mem missing
  have on := Array.all_eq_true_iff_forall_mem.mp tags r mem
  have no := List.all_eq_true.mp excluded r.1 missing
  change beforeTag r.1=true at on
  simp [on] at no

theorem samePlan {src : ByteArray} {v : View} (read : preflight v src=.ok plan) :
    mipsGrowthProtection v src=.ok plan := by
  obtain ⟨dyn,rs,hd,hr,off⟩ := originalRows read
  rw [unchanged v src dyn rs hd hr]
  · exact read
  · intro r mem
    have h := off r mem
    simp [omitted] at h
    simp [mipsGrowthNameTag,h]

def scrub (v : View) (src : ByteArray) := preflight v src >>= fun (a,rs) => erase src a rs
theorem scrubSame {src b : ByteArray} {v : View} (h : scrub v src=.ok b) :
    mipsPathSource v src false=.ok b := by
  obtain ⟨⟨a,rs⟩,plan,result⟩ := peel h
  rw [scrub_requires]; unfold Growth.preflight; rw [samePlan plan]; exact result
end Patchelf.Research.Growth.Legacy
