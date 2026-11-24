import Window
import Editor.ResolutionNote
open Editor Header ResolutionNote
open Std.Rco.HasRcoIntersection (intersection)
namespace ReusedCache
def mapped (src : View) (ps : Array Entry) (p : Entry) : E (List ByteArray) := do
  unless p.file.len == p.extent do throw "partially file-backed runtime note"
  let worlds := Header.pageSizes.filter (Header.compatible ps)
  if worlds.isEmpty then throw "no compatible note page size"
  worlds.mapM fun page => do
    let some pos := ps.findSome? (fun l =>
      let off := p.va+l.file.pos-l.va
      if l.kind == 1 && p.va+l.file.pos ≥ l.va && off+p.file.len ≤ src.size &&
          Header.filePagesWith ps page (fun fl => fl &&& 4 != 0) off p.va p.file.len then some off else none)
      | throw "unmapped runtime note"
    return src.read pos (pos+p.file.len)

def named (src : View) := do (← Section.scope src).lookup? sectionName

def readers (src : View) (f : Format) : E Views := do
  let named := (← named src).map fun s => (scan f (src.area s.file) 4 true).1.head?
  let (_,ps) ← Section.rows src true
  let mut runtime := []
  for p in ps do
    if p.kind != 4 || p.extent == 0 || !covered ps p ||
      (p.alignment ≥ 4 && p.alignment &&& (p.alignment-1) != 0) then continue
    let readings := (← mapped src ps p).map fun b => (scan f b p.alignment).1
    let some first := readings.head? | throw "no compatible note page size"
    unless readings.all (· == first) do throw "ambiguous mapped resolution note"
    runtime := runtime ++ first
  if runtime.head?.any (!validDescriptor ·) then throw "a resolution cache note is already present with an invalid descriptor"
  return ⟨named,runtime⟩

def permitted (src : View) (spans : List Area) (ws : Writes) : Bool :=
  ws.all fun (pos,raw) => spans.all fun a =>
    let ⟨lo,hi⟩ := intersection (pos...(pos+raw.size)) (a.pos...a.stop)
    lo ≥ hi || src.read lo hi == raw.extract (lo-pos) (hi-pos)

theorem mapped_source (src : ByteArray) ps p : mapped (View.source src) ps p = mappedNotes src ps p := rfl
theorem readers_source (src : ByteArray) : readers (View.source src) (format src) = inspect src := rfl
theorem permits_source (src : ByteArray) xs ws : permitted (View.source src) xs ws = preserves src xs ws := rfl
end ReusedCache
