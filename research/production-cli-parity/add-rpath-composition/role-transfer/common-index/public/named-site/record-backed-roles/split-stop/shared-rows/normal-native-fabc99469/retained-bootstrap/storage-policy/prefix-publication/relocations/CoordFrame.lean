import ShiftedRelocations
import Spell
open Patchelf Elf ClassView DirectRelocations EarlierRoot StoredNeeded
namespace PrefixAdd.Reloc

def patchRows (rs : Rows) (addr size off : Nat) : Rows :=
  ((rs.filterMap fun r =>
    if pathTag r.1 then none else some (r.1, if r.1=5 then addr else if r.1=10 then size else r.2)).push (29,off))

theorem coordinates (rs : Rows) (a n o k : Nat) (hk : k ∈ tags) :
    DirectRelocations.coord rs k = DirectRelocations.coord (patchRows rs a n o) k := by
  have safe : k ≠ 5 ∧ k ≠ 10 ∧ k ≠ 15 ∧ k ≠ 29 := by
    simp [tags] at hk; omega
  have skip : (29 == k) = false := beq_eq_false_iff_ne.mpr safe.2.2.2.symm
  unfold DirectRelocations.coord
  congr 1 <;> try rfl
  simp only [patchRows,Array.filter_push,skip,Bool.false_eq_true,if_false,Array.filter_filterMap]
  rw [← Array.filterMap_eq_filter]
  congr 1 <;> try rfl
  funext r
  rcases r with ⟨t,x⟩
  by_cases h : t = k
  · subst t; simp [Option.filter,pathTag,safe.1,safe.2.1,safe.2.2.1,safe.2.2.2]
  · by_cases p : pathTag t <;> simp [p,h,Option.filter,Option.guard]
  all_goals rfl

def extents (q : Offer src text) := (Array.range q.vf.segments.size).filterMap fun i =>
  let f := fieldAt src q.ws q.vf.format q.vf.format.program (q.vf.pht.pos+i*q.vf.format.program.size)
  if f .kind == 2 then some (Span.mk (f .address) (f .fileSize)) else none

theorem extents_ok (q : Offer src text) : extents q = q.vf.dynamicExtents (emit src q.ws) q.vf.pht.pos := by
  simp only [extents,field_fn,View.dynamicExtents]

def sites (r : Rows) := DirectRelocations.roles.filterMap fun p => do
  let a ← (DirectRelocations.coord r p.1).toOption.join
  let n ← (required r p.2).toOption
  guard (n≠0)
  return (a,n)

def sameBacking (q : Offer src text) (v : View) (p : Nat×Nat) : Bool :=
  match v.backing src p.1 p.2, physical q p.1 p.2 with
  | .ok old,.ok new => old == new
  | _,_ => false

theorem payloads (q : Offer src text) (v : View) (r : Rows)
    (owners : (sites r).all (sameBacking q v)=true) (perm : Licensed src q.ws (supports v src r))
    (s : Selected r a n) :
    v.runtimeBytes none src a n=q.vf.runtimeBytes none (emit src q.ws) a n := by
  obtain ⟨p,mem,addr,size,nz⟩ := s
  have sel : (a,n) ∈ sites r := List.mem_filterMap.mpr ⟨p,mem,by simp [addr,size,nz,Except.toOption,guard]⟩
  have ok := List.all_eq_true.mp owners (a,n) sel
  unfold sameBacking at ok
  cases ho : v.backing src a n with
  | error why => simp [ho] at ok
  | ok old =>
    cases hp : physical q a n with
    | error why => simp [ho,hp] at ok
    | ok new =>
      have eq : old=new := by simpa [ho,hp] using ok
      have m : old ∈ supports v src r := List.mem_filterMap.mpr ⟨p,mem,by simp [addr,size,nz,ho,Except.toOption,guard]⟩
      rw [physical_ok] at hp
      simp [View.runtimeBytes,View.runtimeOrigin,ho,hp,←eq,emit_read perm m,pure,bind,Except.bind,Except.pure]
end PrefixAdd.Reloc
