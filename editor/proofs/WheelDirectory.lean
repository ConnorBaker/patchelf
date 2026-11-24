import VersionFields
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

/-- Interpret each requested window using the ordered writes at its original offsets. -/
def sparse (src : ByteArray) (ws : Writes) : (q : Query α) → Option {v // q.run (emit src ws) = v}
  | .done x => some ⟨x,rfl⟩
  | .bytes a k => do
    let ⟨fits⟩ ← verified (a.stop ≤ src.size)
    let ⟨x,h⟩ ← sparse src ws (k (Fit.projected src ws a))
    return ⟨x,by simpa only [Query.run,Fit.window src ws a fits] using h⟩

def projectedTable (src : ByteArray) (ws : Writes) (head : ByteArray) (p : Bool)
    (size : (emit src ws).size = src.size) : Option (Witness (table (emit src ws) head p)) := do
  let f := format head
  let ⟨t,spec⟩ ← acquire (tableSpec head p)
  let ⟨stride⟩ ← verified (t.stride == f.stride p)
  let ⟨nonempty⟩ ← verified (0 < t.count)
  let ⟨room⟩ ← verified (t.pos + t.stride*t.count ≤ src.size)
  let a : Area := ⟨t.pos,t.stride*t.count⟩
  let ⟨rows,found⟩ ← acquire (entries f src.size p t (Fit.projected src ws a))
  have win := Fit.window src ws a room
  have actual := win.symm ▸ found
  return ⟨rows,by
    simpa [table,spec,size,f,stride,nonempty,room,bind,Except.bind,Area.bytes,Area.stop,a] using actual⟩

def predicted (src : ByteArray) (ws : Writes) : Option (Witness (image (emit src ws))) := do
  let ⟨bounded⟩ ← verified (∀ w ∈ ws, w.1+w.2.size ≤ src.size)
  have size := equalSize src ws bounded
  let head : Area := ⟨0,64⟩
  let ⟨room⟩ ← verified (64 ≤ src.size)
  let ⟨fixed⟩ ← verified (preserves src [head] ws = true)
  have hdr := OldStorage.emit_keeps src ws [head] head fixed (by simp) room
  let ⟨(),ok⟩ ← acquire (Header.check (head.bytes src))
  let ⟨ph,hp⟩ ← projectedTable src ws (head.bytes src) true size
  let ⟨sh,hs⟩ ← projectedTable src ws (head.bytes src) false size
  let tables := (ph,sh)
  have dir : readDirectory (emit src ws) = .ok tables := by
    change (emit src ws).extract 0 64 = head.bytes src at hdr
    simp [readDirectory,openDirectory,hdr,ok,hp,hs,bind,Except.bind,pure,Except.pure,tables]
  let ⟨.ok g,shape⟩ ← sparse src ws (geometryQuery tables).run | none
  let area := (Image.strtab g).file
  let ⟨fits⟩ ← verified (area.stop ≤ src.size)
  let proposed := Image.mk (Image.ss g) (Image.ps g) (Image.metadata g) (Image.strtab g) (Image.load g) (Image.dynamic g) (Image.pointer g) (Image.length g) (Image.active g) (Fit.projected src ws area)
  have geom : image (emit src ws) = .ok proposed := by
    simp only [image,dir,shape,Fit.window src ws area fits,bind,Except.bind,pure,Except.pure,proposed,area]
  return ⟨proposed,geom⟩

end Wheel
