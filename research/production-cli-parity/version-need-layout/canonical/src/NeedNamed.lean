import NeedPool
import NeedAdapter
namespace Patchelf.Research.NeedCanonical
open Elf
abbrev AuxFields (α : Type) := UInt32 × UInt16 × UInt16 × α
abbrev NeedFields (α : Type) := UInt16 × α × Array (AuxFields α)

def auxiliaries (pool : StringTable) (fields : Array (AuxFields UInt32)) : Option (Array (AuxFields ByteArray)) :=
  fields.mapM fun a => do return (a.1,a.2.1,a.2.2.1,← pool.lookup a.2.2.2.toNat)

def spell (pool : StringTable) (r : NeedFields UInt32) : Option (NeedFields ByteArray) := do
  let provider ← pool.lookup r.2.1.toNat
  let aux ← auxiliaries pool r.2.2
  return (r.1,provider,aux)

def readNames (e : ElfFile) : Option (Array (NeedFields ByteArray)) := do
  let pool ← linkedPool e
  (← readNeeds e).mapM (spell pool)

def rename (old new : ByteArray) (r : NeedFields ByteArray) : NeedFields ByteArray :=
  (r.1,if r.2.1 = old then new else r.2.1,r.2.2)

private theorem one_name {r : Verneed} (pool : StringTable) (ds : StringSection)
    (old : String) (new : ByteArray) (ix : UInt32)
    (same : ds.toTable.lookup r.vn_file.toNat = some old.toUTF8 ↔
            pool.lookup r.vn_file.toNat = some old.toUTF8)
    (found : pool.lookup ix.toNat = some new) :
    spell pool (r.vn_version,wantedFile ds old ix r,r.aux.map auxMeaning) =
      (rename old.toUTF8 new) <$> spell pool (meaning r) := by
  cases read : pool.lookup r.vn_file.toNat with
  | none =>
    have h : ¬ ds.toTable.lookup r.vn_file.toNat = some old.toUTF8 := by
      intro h; have := same.mp h; simp_all
    simp only [wantedFile,if_neg h,meaning,spell,read,bind,Option.bind,Functor.map,Option.map]
  | some val =>
    by_cases h : val = old.toUTF8
    · subst val
      simp only [wantedFile,if_pos (same.mpr read),spell,meaning,found,read,bind,Option.bind]
      cases auxiliaries pool (r.aux.map auxMeaning) <;> simp [rename]
    · have miss : ¬ds.toTable.lookup r.vn_file.toNat = some old.toUTF8 := by
        intro a; have := same.mp a; rw [read] at this; exact h (Option.some.inj this)
      simp only [wantedFile,if_neg miss,spell,meaning,read,bind,Option.bind]
      cases auxiliaries pool (r.aux.map auxMeaning) <;> simp only [Functor.map,Option.map,rename,if_neg h] <;> rfl

private theorem map_names (xs : Array α) (f : β → γ) (g : α → Option β) (k : α → Option γ)
    (law : ∀ x ∈ xs, k x = f <$> g x) : xs.mapM k = Array.map f <$> xs.mapM g := by
  cases xs with
  | mk xs =>
    have aux (ys : List α) (hy : ∀ y ∈ ys, k y = f <$> g y) :
        ys.mapM k = List.map f <$> ys.mapM g := by
      induction ys with
      | nil => rfl
      | cons a as ih =>
        rw [List.mapM_cons,List.mapM_cons,hy a (by simp),ih (fun y mem => hy y (by simp [mem]))]
        cases g a <;> cases as.mapM g <;> rfl
    rw [List.mapM_toArray,List.mapM_toArray,aux xs (by simpa using law)]
    cases xs.mapM g <;> simp

/-- The input and output independently elect their linked STRTAB. Only spelling equality at the
    actual match test and at the new index is required of the operation's dynstr. -/
theorem named_replacement (e : ElfFile) (idx : e.verneedIdx = some i) (v : VerneedSection)
    (ds : StringSection) (old : String) (new : ByteArray) (ix : UInt32) (fit : Fits v.entries)
    (elected : linkedPool e = some pool)
    (same : ∀ r ∈ v.entries, ds.toTable.lookup r.vn_file.toNat = some old.toUTF8 ↔
        pool.lookup r.vn_file.toNat = some old.toUTF8)
    (stored : pool.lookup ix.toNat = some new) :
    readNames (applyNeeds e (v.rewriteVnFile ds old ix).entries) =
      Array.map (rename old.toUTF8 new) <$> v.entries.mapM (fun r => spell pool (meaning r)) := by
  unfold readNames
  rw [linkedPool_after_apply e idx,elected,replacement e idx v ds old ix fit]
  simp only [bind,Option.bind]
  rw [Array.mapM_map]
  apply map_names
  exact fun r hr => one_name pool ds old new ix (same r hr) stored
end Patchelf.Research.NeedCanonical
