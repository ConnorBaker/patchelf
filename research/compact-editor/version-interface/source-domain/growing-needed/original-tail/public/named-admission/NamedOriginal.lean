import NamedGrowth
import NeededGeometry
open Editor Header Dynamic Acquisition FileReading
open private Image Image.pool Image.strtab Image.dynamic Image.mk image geometryQuery geometryOwners geometryLoad require Row from Editor.Dynamic
open private readingFetch readingLift from NeededGeometry
namespace TableTransport

private theorem via {e : Except String α} {f : α → Except String β} {p : Prop} {x}
    (step : ∀ v, e = .ok v → f v = .ok x → p) (ok : (e >>= f) = .ok x) : p := by
  cases h : e with
  | error err => simp [h,bind,Except.bind] at ok
  | ok v => exact step v h (by simpa [h,bind,Except.bind] using ok)

private theorem endpoint {src : ByteArray} {s : Area} (live : s.len > 0)
    (last : ((Area.mk (s.stop-1) 1).bytes src)[0]? = some 0) :
    s.stop ≤ src.size ∧ (s.bytes src)[(s.bytes src).size-1]? = some 0 := by
  by_cases bound : s.stop ≤ src.size
  · refine ⟨bound,?_⟩
    have sz : (s.bytes src).size = s.len := by unfold Area.bytes; rw [ByteArray.size_extract,Nat.min_eq_left bound]; unfold Area.stop; omega
    have index : s.pos+(s.len-1) = s.stop-1 := by unfold Area.stop; omega
    rw [sz]
    simp only [Area.bytes,Area.stop,getElem?_def,ByteArray.size_extract,ByteArray.getElem_extract] at last ⊢
    split at last <;> split <;> simp_all [Area.stop] <;> omega
  · have empty : ((Area.mk (s.stop-1) 1).bytes src).size = 0 := by
      simp [Area.bytes,Area.stop,ByteArray.size_extract] at *; omega
    simp [empty] at last

private theorem loadEnds {src t h d s p l ld}
    (ok : eval src (geometryLoad t h d s p l) = .ok ld) :
    s.file.stop ≤ src.size ∧ (s.file.bytes src)[(s.file.bytes src).size-1]? = some 0 := by
  rcases t with ⟨⟨ph,ps⟩,sh,ss⟩
  simp only [geometryLoad,evalBind,readingFetch,readingLift,okBind,evalPure] at ok
  revert ok
  apply via; intro a _
  apply via; intro b _
  apply via; intro _ _
  apply via; intro _ req _
  unfold require at req
  split at req
  next yes =>
    simp only [Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq] at yes
    exact endpoint yes.1.1.1.1.2 yes.1.1.2
  next => contradiction

theorem originalPool {src v} (ok : image src = .ok v) :
    Image.pool v = (Image.strtab v).file.bytes src ∧ (Image.strtab v).file.stop ≤ src.size ∧
      (Image.pool v)[(Image.pool v).size-1]? = some 0 := by
  unfold image at ok
  revert ok
  apply via; rintro ⟨⟨ph,ps⟩,sh,ss⟩ _
  apply via; intro g shape h
  cases h
  refine ⟨rfl,?_⟩
  change (Image.strtab g).file.stop ≤ src.size ∧ _ 
  change eval src (geometryQuery _) = _ at shape
  simp only [geometryQuery,evalBind,readingFetch,readingLift,okBind,evalPure] at shape
  revert shape
  apply via; rintro ⟨f,d,s⟩ _
  apply via; intro rows _
  apply via; intro ptr _
  apply via; intro len _
  apply via; intro ld ok h
  cases h
  exact loadEnds ok

end TableTransport
