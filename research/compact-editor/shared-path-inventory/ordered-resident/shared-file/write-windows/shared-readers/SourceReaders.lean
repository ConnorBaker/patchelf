import WheelDirectory
open Editor Header Dynamic Acquisition Wheel FileReading
open private Image Image.mk Image.ss Image.ps Image.metadata Image.load Image.dynamic Image.pointer Image.length Image.active Image.strtab Image.pool E geometryQuery imageAt image from Editor.Dynamic
private abbrev shippedImage := image
namespace Original
def runRaw (file : ByteArray) : Query α → α
  | .done x => x
  | .bytes a k => runRaw file (k (a.bytes file))

def table (b head : ByteArray) (program : Bool) : Except String (Area × Array Entry) := do
  let f := format head
  let t ← tableSpec head program
  unless t.stride == f.stride program && t.count > 0 && t.pos+t.stride*t.count ≤ b.size do
    throw "unsupported ELF table"
  entries f b.size program t (b.extract t.pos (t.pos+t.stride*t.count))

def openDirectory (b : ByteArray) (editing : Bool) : Except String ((Area × Array Entry) × (Area × Array Entry)) := do
  let head := b.extract 0 64
  check head
  if editing && !editFormat head then throw "dynamic editing requires little-endian ELF64"
  return (← table b head true, ← table b head false)

def readDirectory (b : ByteArray) := openDirectory b false
def directory (b : ByteArray) := openDirectory b true

def image (b : ByteArray) : E Image := do
  let tables ← Original.readDirectory b
  let g ← runRaw b (geometryQuery tables).run
  return Image.mk (Image.ss g) (Image.ps g) (Image.metadata g) (Image.strtab g) (Image.load g) (Image.dynamic g) (Image.pointer g) (Image.length g) (Image.active g) ((Image.strtab g).file.bytes b)

end Original
namespace Projected
def viewRun (v : View) : Query α → α
  | .done a => a
  | .bytes a k => viewRun v (k (v.read a.pos a.stop))

theorem runCurrent (v : View) (q : Query α) : viewRun v q = q.run v := by
  induction q with
  | done => rfl
  | bytes a k ih => exact ih _
def tableAt (v : View) (head : ByteArray) (program : Bool) := do
  let f := format head
  let t ← tableSpec head program
  unless t.stride == f.stride program && t.count > 0 && t.pos+t.stride*t.count ≤ v.size do
    throw "unsupported ELF table"
  entries f v.size program t (v.read t.pos (t.pos+t.stride*t.count))

theorem table_source (b head : ByteArray) (p : Bool) :
    tableAt (View.source b) head p = Header.table b head p := rfl

def tables (v : View) := do
  let head := v.read 0 64
  Header.check head
  return (← tableAt v head true,← tableAt v head false)

theorem tables_source (b : ByteArray) : tables (View.source b) = Header.readDirectory b := rfl

def imageAt (v : View) : Except String Image := do
  let tables ← tables v
  let g ← viewRun v (geometryQuery tables).run
  let a := (Image.strtab g).file
  return Image.mk (Image.ss g) (Image.ps g) (Image.metadata g) (Image.strtab g) (Image.load g)
    (Image.dynamic g) (Image.pointer g) (Image.length g) (Image.active g) (v.read a.pos a.stop)

theorem image_source (b : ByteArray) : imageAt (View.source b) = shippedImage b := by
  simp only [imageAt,tables_source,runCurrent]; rfl

def predicted (src : ByteArray) (ws : Writes) : Option (Witness (shippedImage (emit src ws))) :=
  (acquire (imageAt (View.schedule src ws))).map fun v =>
    ⟨v.val,by simpa only [View.schedule_eq,image_source] using v.property⟩

def scopeAt (v : View) : Except String Section.Scope := do
  let head := v.read 0 64
  let rows := do Header.check head; Projected.tableAt v head false
  let ss := (← rows).2
  let a := (← Section.stringTable head ss).file
  return (ss,v.read a.pos a.stop)

end Projected
namespace ReaderEquality
theorem runRaw (b : ByteArray) (q : Query α) : Original.runRaw b q = q.run b := by
  induction q with
  | done => rfl
  | bytes a k ih => exact ih _
theorem table (b head : ByteArray) (program : Bool) :
    Original.table b head program = Header.table b head program := rfl
theorem directory (b : ByteArray) :
    Original.readDirectory b = Header.readDirectory b ∧ Original.directory b = Header.directory b := ⟨rfl,rfl⟩
theorem image (b : ByteArray) : Original.image b = shippedImage b := by
  simp only [Original.image,runRaw]; rfl
theorem imageAtEq (v : View) : Projected.imageAt v = imageAt v := by
  unfold Projected.imageAt imageAt
  have tableEq : Projected.tables v = Header.readDirectory v := rfl
  rw [tableEq]
  cases Header.readDirectory v with
  | error => rfl
  | ok tab => simp only [bind,Except.bind,Projected.runCurrent]; rfl

private theorem recovery {old new target : Except String α} (eq : old = new)
    (f : ∀ x : Witness old, target = .ok x.val) (g : ∀ x : Witness new, target = .ok x.val) :
    (acquire old).map (fun x => (⟨x.val,f x⟩ : Witness target)) =
      (acquire new).map (fun x => (⟨x.val,g x⟩ : Witness target)) := by subst new; rfl

theorem predicted (src ws) : Projected.predicted src ws = Wheel.predicted src ws :=
  recovery (imageAtEq (View.schedule src ws)) _ _
theorem scope (v : View) : Projected.scopeAt v = Section.scope v := rfl
end ReaderEquality
