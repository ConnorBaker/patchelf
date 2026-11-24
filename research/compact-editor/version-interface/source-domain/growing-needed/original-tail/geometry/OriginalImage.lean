import GrowthGeometry
open Editor Header Dynamic FileReading
open private Image Image.pool Image.references Image.editReads image assign place from Editor.Dynamic
namespace TableTransport

/-- The source and its dependency replacement compute the grounded Image of the
file returned by the actual index assignment and tail chooser. -/
def originalImage (src old new : ByteArray) :
    Option ((chosen : Writes × Image) × PLift (∃ v refs memory spans pool ix move,
      let req := replaceNeeded [(old,new)]
      image src = .ok v ∧ Image.references v src = .ok refs ∧ Image.editReads v src refs req = .ok (memory,spans) ∧
      assign (format src) (Image.pool v) refs req false = .ok (pool,ix) ∧
      place v src pool none (some (memory,spans)) false = .ok move ∧ chosen.1 = ix++move ∧
      image (emit src chosen.1) = .ok chosen.2 ∧ Image.pool chosen.2 = pool)) := do
  let ⟨v,hv⟩ ← Wheel.acquire (image src)
  let ⟨original,ho⟩ ← Wheel.acquire (readDirectory src)
  let req := replaceNeeded [(old,new)]
  let ⟨refs,hr⟩ ← Wheel.acquire (Image.references v src)
  let ⟨(m,spans),he⟩ ← Wheel.acquire (Image.editReads v src refs req)
  let ⟨(pool,ix),ha⟩ ← Wheel.acquire (assign (format src) (Image.pool v) refs req false)
  let ⟨move,hm⟩ ← TailGrowth.fromRoom v src pool m spans
  let ⟨known⟩ ← directories src (ix++move) pool.size
  have dir : readDirectory (emit src (ix++move)) = .ok (proposal v pool.size original) := by
    obtain ⟨v',d',a,b,h⟩ := known
    simp_all
  let ⟨g,shape,retained⟩ ← structural src (ix++move) original v pool old dir
  return ⟨(ix++move,g),v,refs,m,spans,pool,ix,move,hv,hr,he,ha,hm,rfl,shape,retained⟩

end TableTransport
