import Geometry
import Rows
open Editor Editor.Dynamic Editor.Header Acquisition
open private Image Row Row.tag Image.pool Image.strtab geometryOwners geometryLoad geometryQuery image unique from Editor.Dynamic
namespace NeededGeometry

def assignment (q : Window src f a) (p : Nat) (v : ByteArray) (n : Nat) : Writes :=
  [(p,v),(q.pos,f.encode n f.width)]

structure Source (src : ByteArray) (tables : Section.Table × Section.Table) (f : Format)
    (dyn str load : Entry) (p l : Row) (q : Window src f dyn.file) (pos : Nat) (v : ByteArray) (n : Nat) : Prop where
  directory : readDirectory src = .ok tables
  owners : (geometryOwners tables).run.run src = .ok (f,dyn,str)
  ptr : unique ((q.active q.old).filter (fun r => Row.tag r == 5)) "requires one DT_STRTAB" = .ok p
  len : unique ((q.active q.old).filter (fun r => Row.tag r == 10)) "requires one DT_STRSZ" = .ok l
  load : (geometryLoad tables ⟨0,f.headerSize⟩ dyn str p l).run.run src = .ok load
  bound : n < 256^f.width
  roomV : pos+v.size ≤ src.size
  roomN : q.pos+(f.encode n f.width).size ≤ src.size
  freeV : directoryFree src pos v.size
  freeN : directoryFree src q.pos (f.encode n f.width).size
  table : preserves src [dyn.file] [(pos,v)]
  pool : preserves src [str.file] (assignment q pos v n)
  poolRoom : str.file.stop ≤ src.size
  ownerFree : Fit.Local.permits (geometryOwners tables).run src (assignment q pos v n)
  loadFree : Fit.Local.permits (geometryLoad tables ⟨0,f.headerSize⟩ dyn str p l).run src (assignment q pos v n)

theorem images (h : Source src tables f dyn str load p l q pos v n) :
    let out := emit src (assignment q pos v n)
    let view := fun k => Fit.Local.inFile (shape tables f dyn str load p l (q.active k)) src
    image src = .ok (view q.old) ∧ image out = .ok (view n) := by
  intro out view
  have d := (dirs pos q.pos v (f.encode n f.width) h.roomV h.roomN h.freeV h.freeN).trans h.directory
  have pt := (q.unchangedOwners n q.old 5 (by decide)) ▸ h.ptr
  have sz := (q.unchangedOwners n q.old 10 (by decide)) ▸ h.len
  have original := fromStages h.owners q.read h.ptr h.len h.load
  have fresh := fromStages ((Fit.Local.same _ _ _ h.ownerFree).trans h.owners)
    (q.written pos v n h.bound h.table) pt sz ((Fit.Local.same _ _ _ h.loadFree).trans h.load)
  have held := OldStorage.emit_keeps src (assignment q pos v n) [str.file] str.file h.pool (by simp) h.poolRoom
  refine ⟨?_,?_⟩
  · simp only [image,h.directory,original,bind,Except.bind,pure,Except.pure,view,Fit.Local.inFile]
  · change image (emit src (assignment q pos v n)) = _
    change readDirectory (emit src (assignment q pos v n)) = _ at d
    change (geometryQuery tables).run.run (emit src (assignment q pos v n)) = _ at fresh
    simp only [image,d,fresh,bind,Except.bind,pure,Except.pure,view,Fit.Local.inFile,shape,held]
end NeededGeometry
