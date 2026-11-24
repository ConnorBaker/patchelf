import Window
open Editor Header Dynamic Acquisition FileReading
open private openDirectory from Editor.Header
open private Image Image.mk Image.ss Image.ps Image.metadata Image.load Image.dynamic Image.pointer Image.length Image.active Image.strtab Image.pool geometryQuery image from Editor.Dynamic
namespace Wheel

abbrev Witness (x : Except String α) := {v // x = .ok v}
def acquire (x : Except String α) : Option (Witness x) := (witness x).toOption

private theorem equalSize (src : ByteArray) (ws : Writes)
    (bounded : ∀ w ∈ ws, w.1+w.2.size ≤ src.size) : (emit src ws).size = src.size := by
  induction ws generalizing src with
  | nil => rfl
  | cons w rest ih =>
    obtain ⟨p,b⟩ := w
    have fit := bounded (p,b) List.mem_cons_self
    have eq : (b.copySlice 0 src p b.size).size = src.size := by
      simp [ByteArray.copySlice_eq_append, ←ByteArray.size_data] at *
      omega
    change (emit _ rest).size = _
    rw [ih _ (by rw [eq]; exact fun w h => bounded w (List.mem_cons_of_mem _ h)),eq]

/-- Interpret the ordinary table specification using only the chosen physical window. -/
private def View.tableAt (v : View) (head : ByteArray) (program : Bool) := do
  let f := format head
  let t ← tableSpec head program
  unless t.stride == f.stride program && t.count > 0 && t.pos+t.stride*t.count ≤ v.size do
    throw "unsupported ELF table"
  entries f v.size program t (v.read t.pos (t.pos+t.stride*t.count))

private theorem View.table_source (b head : ByteArray) (p : Bool) :
    (View.source b).tableAt head p = table b head p := rfl

def projectedTable (src : ByteArray) (ws : Writes) (head : ByteArray) (p : Bool) :
    Option (Witness (table (emit src ws) head p)) :=
  (acquire ((View.schedule src ws).tableAt head p)).map fun v =>
    ⟨v.val,by simpa only [View.schedule_eq,View.table_source] using v.property⟩

private def View.tables (v : View) := do
  let head := v.read 0 64
  Header.check head
  return (← v.tableAt head true,← v.tableAt head false)

private theorem View.tables_source (b : ByteArray) : (View.source b).tables = readDirectory b := rfl

private def View.imageAt (v : View) : Except String Image := do
  let tables ← v.tables
  let g ← v.run (geometryQuery tables).run
  let a := (Image.strtab g).file
  return Image.mk (Image.ss g) (Image.ps g) (Image.metadata g) (Image.strtab g) (Image.load g)
    (Image.dynamic g) (Image.pointer g) (Image.length g) (Image.active g) (v.read a.pos a.stop)

private theorem View.image_source (b : ByteArray) : (View.source b).imageAt = image b := by
  simp only [imageAt,View.tables_source,View.run_source]; rfl

def predicted (src : ByteArray) (ws : Writes) : Option (Witness (image (emit src ws))) :=
  (acquire ((View.schedule src ws).imageAt)).map fun v =>
    ⟨v.val,by simpa only [View.schedule_eq,View.image_source] using v.property⟩

end Wheel
