import OriginalFrame
import OriginalWheel
import OriginalNix
import GeometryInclusion
open Editor Header Dynamic Wheel Fit.Named FileReading
open private equalSize from WheelDirectory
open private Image Image.names Image.active Image.dynamic Image.strtab Image.pool Row.tag Row.value stringTag image withPath withNamedInput require readPath from Editor.Dynamic
namespace Comparison
theorem acquire_ok {x : Except String α} {v} (h : x = .ok v) : acquire x = some ⟨v,h⟩ := by
  simp [acquire,witness_ok h,Except.toOption]
theorem verified_true (p : Prop) [Decidable p] (h : p) : verified p = some ⟨h⟩ := by simp [verified,h]
theorem useBind {f : α → Option β} {a : Option α} {v : α} (ok : a = some v) (h : f v = some x) :
    (a >>= f) = some x := by rw [ok]; exact h
theorem useBindS {f : α → Option β} {a : Option α} {v : α} (ok : a = some v) (h : (f v).isSome) :
    (a >>= f).isSome := by rw [ok]; exact h
theorem getBind {a : Option α} {f : α → Option β} {p : Prop}
    (h : ∀ x, a = some x → (f x).isSome → p) : (a >>= f).isSome → p := by
  cases a with | none => simp | some x => exact h x rfl
def hasValue (o : Option α) (p : α → Prop) := ∃ x, o = some x ∧ p x
theorem hasBind {a : Option α} {f : α → Option β} (h : a = some x) (got : hasValue (f x) p) : hasValue (a >>= f) p := by rw [h]; exact got
theorem head_fmt (src : ByteArray) : format (src.extract 0 64) = format src := by
  have bytes (j : Nat) (small : j < 64) : (src.extract 0 64)[j]? = src[j]? := by
    by_cases h : j < src.size
    · simp [getElem?_def,ByteArray.size_extract,h,ByteArray.getElem_extract] <;> omega
    · simp [getElem?_def,ByteArray.size_extract,h] <;> omega
  simp only [format,bytes 4 (by decide),bytes 5 (by decide)]
theorem project_complete {src ws} {sh : Section.Table} {n dyn str : Entry} {rs : List WordRow} {pool : ByteArray}
    (bounded : ∀ w ∈ ws, w.1+w.2.size ≤ src.size) (room : 64 ≤ src.size)
    (fixed : preserves src [⟨0,64⟩] ws = true) (ok : Header.check (src.extract 0 64) = .ok ())
    (shRead : table (emit src ws) (src.extract 0 64) false = .ok sh)
    (names : Section.stringTable (src.extract 0 64) sh.2 = .ok n) (hb : n.file.stop ≤ src.size)
    (dynAt : namedIn (sh.2,Fit.projected src ws n.file) ".dynamic" = .ok dyn)
    (strAt : namedIn (sh.2,Fit.projected src ws n.file) ".dynstr" = .ok str)
    (data : dyn.kind ≠ 8) (db : dyn.file.stop ≤ src.size) (sb : str.file.stop ≤ src.size)
    (bytes : Fit.projected src ws str.file = pool) (ends : pool[pool.size-1]? = some 0)
    (aligned : dyn.file.pos % (format src).width = 0)
    (scan : queryWords (format src) (Fit.projected src ws dyn.file) = .ok rs) :
    ∃ v, project src ws = some v ∧ v.dyn = dyn ∧ v.str = str ∧ v.pool = pool ∧ v.words = rs := by
  subst pool
  have size := equalSize src ws bounded
  obtain ⟨⟨s,hs⟩,hp⟩ := Option.isSome_iff_exists.mp (table_complete _ _ _ _ size shRead)
  cases Except.ok.inj (hs.symm.trans shRead)
  change hasValue (project src ws) _
  unfold project
  apply hasBind (verified_true _ ⟨bounded,room,fixed⟩)
  apply hasBind (acquire_ok ok)
  apply hasBind hp
  apply hasBind (acquire_ok names)
  apply hasBind (verified_true _ hb)
  apply hasBind (acquire_ok dynAt)
  apply hasBind (acquire_ok strAt)
  apply hasBind (verified_true _ ⟨data,db,sb,ends,(head_fmt src).symm ▸ aligned⟩)
  apply hasBind (acquire_ok ((head_fmt src).symm ▸ scan))
  exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩
end Comparison
