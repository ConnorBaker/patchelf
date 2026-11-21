import MipsSymbolInputs
import Relocations
open Patchelf Elf ClassView Fields MappedVersym
namespace Fields.VersionGrowth
abbrev RelRows (rs : Array Row) :=
  rs.filter (·.1 == 7)=#[] ∧ rs.filter (·.1 == 23)=#[] ∧ rs.filter (·.1 == 36)=#[]

def siteReads (f : Format) (size : Nat) (pages : List LoadPages) (records : ByteArray) :
    Except String (Array InitialWord) :=
  (relativeOffsets f 17 records).mapM fun addr => do
    need (addr+4≤2^32) "overflowing i386 relative relocation site"
    (Array.range 4).mapM fun i => initialOffset pages size (addr+i)

/-- On this 32-bit SysV profile only the main REL coordinate can be present.
Keep all production checks, including the elected world's initial-site access,
even though demandedCount only inspects the record bytes. -/
def relCounts (f : Format) (size : Nat) (pages : List LoadPages) (read : Read) (rs : Array Row) :
    Except String (Array Nat) := do
  let some addr ← DirectRelocations.coord rs 17 | return #[]
  let len ← DirectRelocations.required rs 18
  let entry ← DirectRelocations.coord rs 19
  let count ← DirectRelocations.coord rs 0x6ffffffa
  let stride := f.word*2
  need (entry.all (· == stride) && len%stride == 0 && count.all (· ≤ len/stride))
    "invalid runtime relocation extent"
  let records ← if len==0 then pure .empty else read addr len
  let _ ← siteReads f size pages records
  return #[demandedCount f ⟨17,17,entry,count,records,#[]⟩]

private theorem okBind (a : α) (k : α → Except String β) : Except.ok a >>= k = k a := rfl
private theorem yes (msg : String) : need true msg=.ok () := rfl
set_option linter.unusedSimpArgs false in
theorem relCounts_eq (v : View) (bs : ByteArray) (pages : List LoadPages) (rs : Array Row) (scope : RelRows rs) :
    v.observeRelocationRows bs (some pages) rs (fun f _ t _ => demandedCount f t)=
      relCounts v.format bs.size pages (v.runtimeBytes (some pages) bs) rs := by
  obtain ⟨a,b,c⟩ := scope
  have none (k : Nat) (h : rs.filter (·.1 == k)=#[]) : DirectRelocations.coord rs k=.ok none := by
    unfold DirectRelocations.coord; rw [h]; rfl
  unfold View.observeRelocationRows
  extract_lets f result field required
  have hf : field=DirectRelocations.coord rs := rfl
  have hr : required=DirectRelocations.required rs := rfl
  rw [hf,hr]
  simp only [List.forIn_cons,List.forIn_nil,none 7 a,none 23 b,none 36 c,pure_bind,bind_assoc]
  unfold relCounts
  cases tag : DirectRelocations.coord rs 17 with
  | error => rfl
  | ok ptr =>
    cases ptr with
    | none => rfl
    | some addr =>
      simp [bind_assoc,pure_bind,okBind,yes,Functor.map,Except.map]
      have sites (data : ByteArray) : relativeSites f (some pages) bs 17 data=siteReads f bs.size pages data := rfl
      repeat' (apply bind_congr; intro)
      split
      · simp only [sites]; cases siteReads f bs.size pages .empty <;> rfl
      · simp only [bind_assoc]
        apply bind_congr; intro data
        simp only [sites]; cases siteReads f bs.size pages data <;> rfl
end Fields.VersionGrowth

namespace Fields.VersionGrowth
theorem relForward (f : Format) (size : Nat) (pages : List LoadPages) (a b : Read) (rs : Array Row)
    (ok : ∀ va n, Preserves (a va n) (b va n)) :
    Preserves (relCounts f size pages a rs) (relCounts f size pages b rs) := by
  unfold relCounts
  apply seq (same _)
  rintro (_|addr)
  · exact same _
  repeat' (apply seq (same _); intro)
  split
  · exact same _
  · apply seq (ok _ _)
    intro data
    exact same _
end Fields.VersionGrowth
