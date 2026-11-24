import Frame
import Editor.Dynamic
import Batteries.Tactic.OpenPrivate
open Editor Editor.Header Acquisition
open private Image Image.mk Image.ss Image.ps Image.metadata Image.load Image.dynamic Image.pointer Image.length Image.active Image.strtab Image.pool geometryQuery imageAt image Image.objectValues Image.dynamicObjects from Editor.Dynamic

namespace Fit.Local
def permits (q : Query α) (src : ByteArray) (ws : Writes) :=
  preserves src (q.spans src) ws && (q.spans src).all (fun a => a.stop ≤ src.size)

theorem same (q : Query α) (src : ByteArray) (ws : Writes) (safe : permits q src ws = true) :
    q.run (emit src ws) = q.run src := by
  obtain ⟨bytes,bounds⟩ := Bool.and_eq_true_iff.mp safe
  apply q.locality
  intro a ha
  exact OldStorage.emit_keeps _ _ _ _ bytes ha (of_decide_eq_true (List.all_eq_true.mp bounds a ha))

def inFile (g : Image) (src : ByteArray) : Image := Image.mk (Image.ss g) (Image.ps g) (Image.metadata g) (Image.strtab g) (Image.load g) (Image.dynamic g) (Image.pointer g) (Image.length g) (Image.active g) ((Image.strtab g).file.bytes src)

theorem geometryObjects (src raw : ByteArray) (i : Nat) (bound : i+raw.size ≤ src.size)
    (free : directoryFree src i raw.size = true) (tables : Section.Table × Section.Table)
    (d : readDirectory src = .ok tables) (geometry : (geometryQuery tables).run.run src = .ok g)
    (safe : permits (geometryQuery tables).run src [(i,raw)] = true)
    (touched : permits (Image.objectValues g).run src [(i,raw)] = true)
    (original : (Image.objectValues g).run.run src = .ok objects) :
    let out := emit src [(i,raw)]
    image src = .ok (inFile g src) ∧ image out = .ok (inFile g out) ∧
    Image.dynamicObjects (inFile g src) src = .ok objects ∧
    Image.dynamicObjects (inFile g out) out = .ok objects := by
  intro out
  have hd : readDirectory out = .ok tables := by
    obtain ⟨pre,old,post,start,width,rfl,emitted⟩ := splitWrite src raw i bound
    change readDirectory (raw.copySlice 0 _ i _) = _
    rw [← emitted]
    exact (directoryFrame false _ _ _ _ width.symm (by simpa only [start,width] using free)).trans d
  have obj := (same _ _ _ touched).trans original
  refine ⟨?_,?_,original,obj⟩
  · simp only [image,imageAt,View.area_source,d,geometry,bind,Except.bind,pure,Except.pure,inFile]
  · have fresh : (geometryQuery tables).run.run out = .ok g := (same _ _ _ safe).trans geometry
    simp only [image,imageAt,View.area_source,hd,bind,Except.bind,fresh,pure,Except.pure,inFile]
end Fit.Local
