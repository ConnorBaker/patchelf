import Readback
import PageMode
open Editor Header Dynamic
open private Image Image.pool Image.strtab Image.ps Image.ss Image.metadata Image.load Image.placementReads
  nameIndex place image from Editor.Dynamic
namespace ExistingLoad

/-- The actual allocation prefix returns these dynamic operands and bytes.
    Decode the same program table and read the new and old indexes from the staged file. -/
theorem original_add_stage (src name : ByteArray) (v : Image) (pg : Option Nat)
    (original : image src = .ok v) (clean : 0 ∉ name.data) (miss : ∀ i < (Image.pool v).size, StringPool.lookup (Image.pool v) i ≠ .ok name)
    (pool : ByteArray) (poolAt : (Image.strtab v).file.bytes src = pool) (elected : Image.pool v = pool)
    (tail : ByteArray) (spelling : tail = name.push 0)
    (memory : MemorySupport) (spans : List Area) (readers : Image.placementReads v src = .ok (memory,spans))
    (space : Space src (Image.ps v) (Image.ss v) (Image.metadata v) (Image.strtab v) (Image.load v) (pool++tail).size)
    (size : (Image.strtab v).file.len = pool.size)
    (ws : Writes) (requested : ws = assignments v src (pool++tail)) (agree : preserves src spans ws)
    (apart : ∀ w ∈ fields v src (pool++tail).size,
      w.1+w.2.size ≤ (Image.strtab v).file.pos ∨ (Image.strtab v).file.pos+(pool++tail).size ≤ w.1)
    (spec : TableSpec) (programs : tableSpec (src.extract 0 64) true = .ok spec)
    (head : 64 ≤ src.size) (directory : spec.pos+spec.stride*spec.count ≤ src.size)
    (within : ∀ w ∈ ws, w.1+w.2.size ≤ src.size)
    (framed : preserves src [⟨0,64⟩,⟨spec.pos,spec.stride*spec.count⟩] ws) :
    let out := emit src ws
    let bytes := (Area.mk (Image.strtab v).file.pos (pool++tail).size).bytes out
    (do
      let (added,pool) ← ([name].mapM fun n => do return (1,← nameIndex 0 n)).run (Image.pool v)
      return (added,emit src (← place v src pool pg))) = .ok ([(1,pool.size)],out) ∧
    table out (out.extract 0 64) true = table src (src.extract 0 64) true ∧
    StringPool.lookup bytes pool.size = .ok name ∧
    (∀ i x, StringPool.lookup pool i = .ok x → StringPool.lookup bytes i = .ok x) ∧
    prependNames src 1 [name] pg = prependNames src 1 [name] none := by
  subst requested elected spelling
  have absent := absent_from_scan _ _ miss
  have tableOK := program_table src _ spec programs head directory within framed
  have room : (Image.strtab v).file.stop+(name.push 0).size ≤ src.size := by
    simpa only [Area.stop,size,ByteArray.size_append,Nat.add_assoc] using space.backed
  have bytes := appended_pool src (Image.pool v) (name.push 0) _ _ poolAt size room apart
  refine ⟨staged _ _ _ _ clean absent _ _ readers space agree pg,tableOK,?_,?_,? _⟩
  · simp only [assignments,bytes]
    exact StringPool.allocated _ _ clean
  · intro i x h
    simp only [assignments,bytes]
    exact StringPool.retained _ _ h
  · exact needed_same_page src name pg v original clean absent memory spans readers space agree
end ExistingLoad
#print axioms ExistingLoad.original_add_stage
