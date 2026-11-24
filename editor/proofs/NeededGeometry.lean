import FileReading
import Editor.DynamicPrefixProof

/-! Original directory and staged DYNAMIC extraction used by the fitting tag change. -/
open Editor Header Dynamic Acquisition FileReading
open private Row Row.tag Row.value rowsAt Image Image.mk geometryLoad geometryOwners geometryQuery unique from Editor.Dynamic
namespace NeededGeometry

private theorem oneDirectory (src raw : ByteArray) (i : Nat) (bound : i+raw.size ≤ src.size)
    (free : directoryFree src i raw.size) :
    let out := raw.copySlice 0 src i raw.size
    readDirectory out = readDirectory src ∧ out.extract 0 64 = src.extract 0 64 := by
  obtain ⟨pre,old,post,start,width,rfl,put⟩ := splitWrite src raw i bound
  have free' : directoryFree (pre++old++post) pre.size old.size := by simpa only [start,width] using free
  rw [←put]
  exact ⟨directoryFrame false _ _ _ _ width.symm free',
    (Area.mk 0 64).bytes_replace pre old raw post width.symm (.inl (of_decide_eq_true (Bool.and_eq_true_iff.mp free').1))⟩

theorem dirs {src : ByteArray} (p q : Nat) (v n : ByteArray)
    (bp : p+v.size ≤ src.size) (bq : q+n.size ≤ src.size)
    (vp : directoryFree src p v.size) (np : directoryFree src q n.size) :
    readDirectory (emit src [(p,v),(q,n)]) = readDirectory src := by
  let b := v.copySlice 0 src p v.size
  obtain ⟨dir,head⟩ := oneDirectory src v p bp vp
  have sz : b.size = src.size := by simp [b,ByteArray.copySlice_eq_append,ByteArray.size_extract];omega
  exact (oneDirectory b n q (sz ▸ bq) (by simpa only [b,directoryFree,head] using np)).1.trans dir

private theorem readingFetch (b : ByteArray) (a : Area) : (fetch a).run.run b = .ok (a.bytes b) := rfl

private theorem readingLift (b : ByteArray) (e : Except String α) : (liftM e : Reading α).run.run b = e := by cases e <;> rfl

def shape (tables : Section.Table × Section.Table) (f : Format) (dyn str load : Entry) (p l : Row) (active : List Row) :=
  Image.mk tables.2.2 tables.1.2 [⟨0,f.headerSize⟩,tables.1.1,tables.2.1] str load dyn p l active .empty

theorem fromStages {src : ByteArray} {tables f dyn str active p l load}
    (before : (geometryOwners tables).run.run src = .ok (f,dyn,str))
    (rows : rowsAt f dyn.file (dyn.file.bytes src) = .ok active)
    (ptr : unique (active.filter (fun r => Row.tag r == 5)) "requires one DT_STRTAB" = .ok p)
    (len : unique (active.filter (fun r => Row.tag r == 10)) "requires one DT_STRSZ" = .ok l)
    (after : (geometryLoad tables ⟨0,f.headerSize⟩ dyn str p l).run.run src = .ok load) :
    (geometryQuery tables).run.run src = .ok (shape tables f dyn str load p l active) := by
  rcases tables with ⟨⟨pht,ps⟩,sht,ss⟩
  change eval src (geometryQuery _) = _
  simp only [geometryQuery,evalBind,before,okBind,readingFetch,readingLift,rows,ptr,len,after]
  rfl

end NeededGeometry
