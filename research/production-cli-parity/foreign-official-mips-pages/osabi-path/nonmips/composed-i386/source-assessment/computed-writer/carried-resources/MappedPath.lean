import ProjectedDynamic
open Patchelf Elf ClassView StoredNeeded I386Insertion
namespace I386Image

theorem Model.payload (p : Model) (g : p.Frame) :
    (Span.mk p.move.file.pos p.move.payload.size).bytes p.out=p.move.payload := by
  have eq : p.out=copyPool p.move.payload (splice (emit p.src p.ws) p.cut p.advance) p.move.file.pos := by
    simp [Model.out,placed,installMoves,copyPool,splice,g.install.length]; split <;> simp_all
  rw [eq]
  apply copied_pool
  rw [splice_size _ _ _ (by simpa only [emit_size] using g.install.cutFits),emit_size]
  have bound := g.install.payload
  omega

def Model.mappedPath (p : Model) (g : p.Frame) (w : Geometry p) (rows : Array (Nat × Nat))
    (active : p.v.activeRuntimeRows p.out w.ext.pos w.ext.len (some w.pages)=.ok rows) :
    Except String {refs // p.v.mappedRefs p.out w.pages w.origin=.ok refs ∧ refStrings p.move.payload rows=.ok refs} := do
  let coord := fun tag => dynamicValue rows tag "runtime string-table coordinate" "missing tag"
  let ⟨a,ptr⟩ ← getRead (coord 5)
  let ⟨n,len⟩ ← getRead (coord 10)
  let ⟨pos,back,_⟩ ← p.origin g w a n
  let ⟨owned⟩ ← demand (pos=p.move.file.pos ∧ n=p.move.payload.size) "mapped string pool selects different file bytes"
  let ⟨r,names⟩ ← getRead (refStrings p.move.payload rows)
  return ⟨r,by
    have wire : p.v.runtimeBytes (some w.pages) p.out a n=.ok p.move.payload := by
      unfold View.runtimeBytes
      rw [back]
      exact congrArg Except.ok (by simpa only [owned.1,owned.2] using p.payload g)
    have pool : p.v.mappedPool p.out w.pages rows=.ok (a,p.move.payload) := by
      dsimp only [coord] at ptr len
      simp only [View.mappedPool,ptr,len,bind,Except.bind,wire,pure,Except.pure]
    have dyn : p.v.mappedDynamic p.out w.pages w.origin=.ok (w.ext.pos,rows) := by
      unfold View.mappedDynamic
      rw [w.declared]
      change (do return (w.ext.pos,← p.v.activeRuntimeRows p.out w.ext.pos w.ext.len (some w.pages)))=_
      rw [active]; rfl
    simp [View.mappedRefs,View.mappedStringTable,dyn,pool,names,bind,Except.bind,pure,Except.pure],names⟩
end I386Image
#print axioms I386Image.Model.mappedPath
