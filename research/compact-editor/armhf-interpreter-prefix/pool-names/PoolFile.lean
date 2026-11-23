import Projection

namespace WindowFile
open Editor Header

/-- Subsequent assignments cannot undo a new pool at the end of one assignment
    when they frame its actual bytes. Earlier assignments may grow the file. -/
theorem installed_pool (src lead pool : ByteArray) (pos : Nat) (before after : Writes)
    (fits : pos ≤ src.size)
    (apart : ∀ w ∈ after, pos+lead.size+pool.size ≤ w.1 ∨ w.1+w.2.size ≤ pos+lead.size) :
    (Area.mk (pos+lead.size) pool.size).bytes
      (emit src (before ++ (pos,lead++pool)::after)) = pool := by
  let staged := emit src before
  have grows (s : ByteArray) (ws : Writes) : s.size ≤ (emit s ws).size := by
    induction ws generalizing s with
    | nil => exact Nat.le_refl _
    | cons w ws ih =>
      refine Nat.le_trans ?_ (ih (w.2.copySlice 0 s w.1 w.2.size))
      simp [ByteArray.copySlice_eq_append]; omega
  let first := staged.extract 0 pos
  have start : first.size = pos := by
    simp only [first,ByteArray.size_extract,Nat.sub_zero]; exact Nat.min_eq_left (Nat.le_trans fits (grows src before))
  let out := (lead++pool).copySlice 0 staged pos (lead++pool).size
  let trail := staged.extract (pos+(lead++pool).size) staged.size
  have put : out = (first++lead)++pool++trail := by
    unfold out; rw [ByteArray.copySlice_eq_append]; change _ ++ (lead++pool).extract 0 (0+(lead++pool).size) ++ staged.extract (pos+min (lead++pool).size ((lead++pool).size-0)) staged.size = _
    simp only [first,trail,Nat.zero_add,Nat.sub_zero,Nat.min_self,ByteArray.extract_zero_size,ByteArray.append_assoc]
  have atPool : (Area.mk (pos+lead.size) pool.size).bytes out = pool := by
    rw [put,←start,←ByteArray.size_append]; unfold Area.bytes Area.stop
    dsimp; rw [←ByteArray.size_append,ByteArray.extract_append_size_left,
      ByteArray.extract_append_eq_right rfl (by simp)]
  have bound : (Area.mk (pos+lead.size) pool.size).stop ≤ out.size := by
    simp [put,start,Area.stop]
  change _ = _
  rw [emit,List.foldl_append,List.foldl_cons]
  exact (original_field (b := out) (ws := after) bound apart).trans atPool

/-- Elect the resulting named string section using the product section reader.
    Only directory and section-name windows are interpreted through the schedule.
    String meanings follow from the source pool and its constructor. -/
structure PoolFile (out old name : ByteArray) (idx : Nat) where
  site : Section.Site
  selected : Section.site out ".dynstr".toUTF8 = .ok site
  requested : StringPool.lookup (site.entry.file.bytes out) idx = .ok name
  retained : ∀ {i n}, StringPool.lookup old i = .ok n →
    StringPool.lookup (site.entry.file.bytes out) i = .ok n

def atPool (src lead : ByteArray) {old name : ByteArray} (p : StringPool.Choice old name)
    (pos : Nat) (before after : Writes) : Except String
      (PoolFile (emit src (before ++ (pos,lead++p.bytes)::after)) old name p.index) := do
  let ws := before ++ (pos,lead++p.bytes)::after
  let f := ws.foldl put (original src)
  let ⟨s,hs⟩ ← MonadAttach.attach (m := ExceptT String Id)
    (Section.siteUsing ".dynstr".toUTF8 (f.read 0 64) (Section.rowsUsing f.len f.read false)
      (fun a => f.read a.pos a.stop))
  if h : pos ≤ src.size ∧ s.entry.file.pos = pos+lead.size ∧ s.entry.file.len = p.bytes.size ∧
      after.all (fun w => decide (pos+lead.size+p.bytes.size ≤ w.1 ∨ w.1+w.2.size ≤ pos+lead.size)) then
    have pool := installed_pool src lead p.bytes pos before after h.1
      (fun w hw => of_decide_eq_true (List.all_eq_true.mp h.2.2.2 w hw))
    have rect : s.entry.file = ⟨pos+lead.size,p.bytes.size⟩ := by
      cases he : s.entry.file with | mk i n => simp_all
    have here : s.entry.file.bytes (emit src ws) = p.bytes := rect ▸ pool
    return ⟨s,by have q := fold_original src ws; change f = _ at q; rwa [q] at hs,
      by change StringPool.lookup (s.entry.file.bytes (emit src ws)) _ = _; rw [here]; exact p.reads,by
        intro i n oldAt
        rw [here]; rcases p.grows with ⟨tail,eq⟩; rw [eq]
        exact StringPool.retained old tail oldAt⟩
  throw "elected string pool lacks a framed original allocation"
end WindowFile
