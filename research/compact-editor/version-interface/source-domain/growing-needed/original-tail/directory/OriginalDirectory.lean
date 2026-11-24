import TailBacking
open Editor Header Dynamic FileReading
open private Image Image.pool Image.references Image.editReads Image.load Image.strtab image assign place backing from Editor.Dynamic
namespace TableTransport

/-- The original package and its one replacement request determine all the indices,
the chosen file writes, both directories and the grown pool's file mapping. -/
def originalDirectory (src old new : ByteArray) : Option (PLift (∃ v dirs refs memory spans pool ix move,
    let req := replaceNeeded [(old,new)]
    image src = .ok v ∧ readDirectory src = .ok dirs ∧ Image.references v src = .ok refs ∧
    Image.editReads v src refs req = .ok (memory,spans) ∧
    assign (format src) (Image.pool v) refs req false = .ok (pool,ix) ∧
    place v src pool none (some (memory,spans)) false = .ok move ∧
    let d := proposal v pool.size dirs; let l := Image.load v; let s := Image.strtab v
    readDirectory (emit src (ix++move)) = .ok d ∧
    backing d.1.2 (TypedRows.relocate s l.file.stop l.file.stop pool.size) =
      .ok (TypedRows.enlarge l (l.file.stop+pool.size)))) := do
  let ⟨v,hv⟩ ← Wheel.acquire (image src)
  let ⟨dirs,hd⟩ ← Wheel.acquire (readDirectory src)
  let req := replaceNeeded [(old,new)]
  let ⟨refs,hr⟩ ← Wheel.acquire (Image.references v src)
  let ⟨(m,spans),he⟩ ← Wheel.acquire (Image.editReads v src refs req)
  let ⟨(pool,ix),ha⟩ ← Wheel.acquire (assign (format src) (Image.pool v) refs req false)
  let ⟨move,hm⟩ ← TailGrowth.fromRoom v src pool m spans
  let ⟨tables⟩ ← directories src (ix++move) pool.size
  let ⟨owner⟩ ← mapping dirs.1.2 (Image.load v) (Image.strtab v) pool.size
  return ⟨v,dirs,refs,m,spans,pool,ix,move,hv,hd,hr,he,ha,hm,by
    obtain ⟨v',dirs',hv',hd',hs⟩ := tables
    simp_all,owner⟩

end TableTransport
