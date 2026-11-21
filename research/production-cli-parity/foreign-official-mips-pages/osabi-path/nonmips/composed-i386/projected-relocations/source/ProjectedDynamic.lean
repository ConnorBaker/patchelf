import GeometrySource
import RowDecoder
open Patchelf Elf ClassView StoredNeeded I386Insertion
namespace I386Image

def Model.origin (p : Model) (g : p.Frame) (w : Geometry p) (addr n : Nat) :
    Except String {pos // p.v.runtimeOrigin (some w.pages) p.out addr n=.ok ⟨pos,n⟩ ∧ pos+n≤p.size} := do
  match h : pageOrigin w.pages ⟨addr,n⟩ with
  | none => throw "runtime span lacks one source-projected backing"
  | some pos =>
    let ⟨fits⟩ ← demand (pos+n≤p.size) "projected runtime span outside file"
    have fit : pos+n≤p.out.size := by rw [placed_size _ _ g.install]; exact fits
    return ⟨pos,by simp [View.runtimeOrigin,h,need,fit,pure,Except.pure,bind,Except.bind],fits⟩

def Model.active (p : Model) (g : p.Frame) (w : Geometry p) (rows : Array (Nat × Nat)) :
    Except String (PLift (p.v.activeRuntimeRows p.out w.ext.pos w.ext.len (some w.pages)=.ok rows)) := do
  let f := p.format
  let stride := f.dynamic.size
  let ⟨whole⟩ ← demand (w.ext.len%stride=0) "partial DYNAMIC"
  let ⟨room⟩ ← demand (rows.size<w.ext.len/stride) "no source-projected terminator"
  let ⟨o,mapped,inside⟩ ← p.origin g w w.ext.pos w.ext.len
  let base := fun i => o+i*stride
  let row := fun i => p.row f.dynamic (base i)
  let ⟨fields⟩ ← demand (∀ i : Fin rows.size, p.support f.dynamic (base i) ∧ rows[i].1≠0 ∧
    row i .tag=rows[i].1 ∧ row i .value=rows[i].2) "source DYNAMIC fields disagree with rows"
  let ⟨term⟩ ← demand (p.support f.dynamic (base rows.size) ∧ row rows.size .tag=0) "source DYNAMIC terminator"
  have fit : (Span.mk o w.ext.len).within p.out.size := by
    simpa [Span.within,placed_size _ _ g.install] using inside
  have seen := CompactProof.decode_rows p.format p.out ⟨o,w.ext.len⟩ rows fit whole room
    (fun i => by
      have k := fields i
      have actual := rowAt_eq (f:=f) p.src p.ws g.install k.1
      exact ⟨k.2.1,(congrFun actual .tag).trans k.2.2.1,(congrFun actual .value).trans k.2.2.2⟩)
    ((congrFun (rowAt_eq (f:=f) p.src p.ws g.install term.1) .tag).trans term.2)
  have exactLen : w.ext.len/p.v.format.dynamic.size*p.v.format.dynamic.size=w.ext.len :=
    Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero whole)
  return ⟨by unfold View.activeRuntimeRows; dsimp only; rw [exactLen,mapped]; simpa only [bind_pure] using seen⟩

def Model.mappedBytes (p : Model) (g : p.Frame) (w : Geometry p) (addr n : Nat) :
    Except String {b // p.v.runtimeBytes (some w.pages) p.out addr n=.ok b} := do
  let ⟨pos,mapped,_⟩ ← p.origin g w addr n
  let old := oldAt p.cut p.advance pos
  let q : Span := ⟨old,n⟩
  let ⟨ok⟩ ← demand (physical p.cut p.advance old=pos ∧ old+n≤p.src.size ∧ Window p.cut p.advance p.move q)
    "runtime read intersects unprojected storage"
  have wire : (Span.mk pos n).bytes p.out=ModeVersions.assignedWindow p.src p.ws q ok.2.1 := by
    have eq := projected p.src p.ws g.install q ok.2.1 ok.2.2
    change (Span.mk (physical p.cut p.advance old) n).bytes p.out=_ at eq
    simpa only [ok.1] using eq
  return ⟨_,by unfold View.runtimeBytes; rw [mapped]; exact congrArg Except.ok wire⟩
end I386Image
#print axioms I386Image.Model.active
