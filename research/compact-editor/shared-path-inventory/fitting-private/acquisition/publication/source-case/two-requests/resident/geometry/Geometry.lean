import Support
open Editor Editor.Dynamic Editor.Header Acquisition
open private Image Image.mk Image.ss Image.ps Image.active Image.length Image.strtab Image.pool Image.dynamic
  Image.pointer Image.load Image.metadata Row Row.tag Row.value Row.operand rowsAt unique geometryLoad geometryOwners geometryQuery image
  from Editor.Dynamic
namespace NeededGeometry

private theorem runBind (b : ByteArray) (q : Query α) (k : α → Query β) :
    (q.bind k).run b = (k (q.run b)).run b := by
  induction q with
  | done => rfl
  | bytes _ _ ih => exact ih _

private theorem readingBind (b : ByteArray) (q : Reading α) (k : α → Reading β) :
    (q >>= k).run.run b = (q.run.run b >>= fun x => (k x).run.run b) := by
  change (Query.bind q.run _).run b = _
  rw [runBind]
  cases q.run.run b <;> rfl

private theorem cb {a : α} (k : α → Except String β) : (Except.ok a >>= k) = k a := rfl

private theorem readingFetch (b : ByteArray) (a : Area) : (fetch a).run.run b = .ok (a.bytes b) := rfl

private theorem readingLift (b : ByteArray) (e : Except String α) : (liftM e : Reading α).run.run b = e := by cases e <;> rfl

def shape (tables : Section.Table × Section.Table) (f : Format) (dyn str load : Entry) (p l : Row) (active : List Row) :=
  Image.mk tables.2.2 tables.1.2 [⟨0,f.headerSize⟩,tables.1.1,tables.2.1] str load dyn p l active .empty

theorem fromStages {src tables f dyn str active p l load}
    (before : (geometryOwners tables).run.run src = .ok (f,dyn,str))
    (rows : rowsAt f dyn.file (dyn.file.bytes src) = .ok active)
    (ptr : unique (active.filter (fun r => Row.tag r == 5)) "requires one DT_STRTAB" = .ok p)
    (len : unique (active.filter (fun r => Row.tag r == 10)) "requires one DT_STRSZ" = .ok l)
    (after : (geometryLoad tables ⟨0,f.headerSize⟩ dyn str p l).run.run src = .ok load) :
    (geometryQuery tables).run.run src = .ok (shape tables f dyn str load p l active) := by
  rcases tables with ⟨⟨pht,ps⟩,sht,ss⟩
  simp only [geometryQuery,readingBind,before,cb,readingFetch,readingLift,rows,ptr,len,after]
  rfl

end NeededGeometry
