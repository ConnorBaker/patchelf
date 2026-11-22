import Installed
import ScalarRole
open Patchelf Elf ClassView StoredNeeded PoolAppend StoredMeaning
namespace EarlierRoot

/-- An elected address with an affine, file-backed origin in this activation. -/
theorem sameBytes (before after : View) (origin : before.runtimeOrigin (some ls) src addr len=.ok s)
    (keep : Licensed src ws [s]) :
    after.runtimeBytes (some ls) (emit src ws) addr len=.ok (s.bytes src) := by
  have h : after.runtimeOrigin (some ls) (emit src ws) addr len=.ok s := by
    rw [origin_same];exact origin
  simp only [View.runtimeBytes,h,emit_read keep List.mem_cons_self,pure,Except.pure]

def read (v : View) (bs : ByteArray) (ls : List LoadPages) (tab : Span) := do
  let rows ← v.activeRuntimeRows bs tab.pos tab.len (some ls)
  return (rows,← v.mappedPool bs ls rows)

abbrev coord (rs : Array (Nat × Nat)) (k : Nat) :=
  dynamicValue rs k "runtime string-table coordinate" "missing tag"

theorem sameTable (before after : View) (format : after.format=before.format)
    (origin : before.runtimeOrigin (some ls) src tab.pos (tab.len/before.format.dynamic.size*before.format.dynamic.size)=.ok s)
    (n : Numeric src ws before.format s rs) (strtab : coord rs 5=.ok addr) (strsz : coord rs 10=.ok len)
    (pool : before.runtimeOrigin (some ls) src addr len=.ok sp) (keep : Licensed src ws [sp]) :
    read after (emit src ws) ls tab=.ok (rs,addr,sp.bytes src) := by
  have orig : after.runtimeOrigin (some ls) (emit src ws) tab.pos (tab.len/before.format.dynamic.size*before.format.dynamic.size)=.ok s := by
    rw [origin_same];exact origin
  have bytes := sameBytes before after pool keep
  unfold coord at strtab strsz
  simp only [read,View.activeRuntimeRows,format,orig,numeric_rows n,
    View.mappedPool,strtab,strsz,bytes,bind,pure,Except.bind,Except.pure]

/-- Applicability uses only the original elected table, its first NULL, the pool coordinates it supplies,
    the original ordered page map, and the values the proposed assignments would supply at those reads. -/
def license (v : View) (src : ByteArray) (ws : Words) (ls : List LoadPages) (t : Span) := do
  let rs ← v.activeRuntimeRows src t.pos t.len (some ls)
  let s ← v.runtimeOrigin (some ls) src t.pos (t.len/v.format.dynamic.size*v.format.dynamic.size)
  let a ← coord rs 5
  let n ← coord rs 10
  let pool ← v.runtimeOrigin (some ls) src a n
  return decide (Numeric src ws v.format s rs ∧ Licensed src ws [pool])

theorem license_sound (format : after.format=before.format)
    (h : license before src ws ls t=.ok true) :
    ∃ value, read before src ls t=.ok value ∧ read after (emit src ws) ls t=.ok value := by
  unfold license at h
  cases rows : before.activeRuntimeRows src t.pos t.len (some ls) <;> simp only [rows,bind,Except.bind] at h
  next => contradiction
  next rs =>
    cases origin : before.runtimeOrigin (some ls) src t.pos (t.len/before.format.dynamic.size*before.format.dynamic.size) <;>
      simp only [origin] at h
    next => contradiction
    next s =>
      cases a : coord rs 5 <;> simp only [a] at h
      next => contradiction
      next addr =>
        cases n : coord rs 10 <;> simp only [n] at h
        next => contradiction
        next len =>
          cases p : before.runtimeOrigin (some ls) src addr len <;> simp only [p] at h
          next => contradiction
          next sp =>
            have hn : Numeric src ws before.format s rs ∧ Licensed src ws [sp] := by simpa [pure,Except.pure] using h
            refine ⟨_,?_,sameTable before after format origin hn.1 a n p hn.2⟩
            unfold coord at a n
            simp only [read,rows,View.mappedPool,a,n,View.runtimeBytes,p,pure,Except.pure,bind,Except.bind]

end EarlierRoot
