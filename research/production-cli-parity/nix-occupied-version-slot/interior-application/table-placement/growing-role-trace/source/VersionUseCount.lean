import VersionUseTables
import GrowthVersionWindow
open Patchelf.Elf ClassView DirectRelocations
namespace FixedOrigin.Version

abbrev Uses := Array (Nat × Nat × Nat)
def usesObserver (collect : Bool) (fmt : Format) (_ : Nat) (t : RelocationTable) (_ : Array InitialWord) :=
  (t.role,if t.kind == 7 then relaNameUses64 fmt t.records t.role collect else (0,#[]))
def flattened (ts : Array (Nat × Nat × Uses)) : Uses := ts.foldl (fun acc t => acc ++ t.2.2) #[]

private theorem peel {op : Except String α} {k : α → Except String β} (h : (op >>= k) = .ok x) :
    ∃ a, op = .ok a ∧ k a = .ok x := by cases e : op <;> simp_all [bind,Except.bind]

theorem count_rows (v : View) (src : ByteArray) (layers : List LoadPages) (rs : Rows)
    {c : RuntimeNameCounts64} (h : v.runtimeNameCounts64 src layers rs = .ok c) :
    ∃ rows, v.observeRelocationRows src (some layers) rs (usesObserver (rs.any (·.1 == 0x6ffffff0))) false
      = .ok rows ∧ c.uses = flattened rows := by
  unfold View.runtimeNameCounts64 at h
  repeat' first
    | solve | cases Except.ok.inj h; exact ⟨_,by assumption,rfl⟩
    | obtain ⟨val,hit,h⟩ := peel h
    | split at h
end FixedOrigin.Version
#print axioms FixedOrigin.Version.count_rows
