import Prefix
open Editor Editor.Header
namespace Editor.Dynamic
open private join_read from Editor.DynamicPrefixProof
open private nameIndex prefix_size from Editor.Dynamic

/-- Assemble one named row at any ordinal of a packed stopped original. The
    elected string index and all previous successful pool readings agree. -/
theorem nameAtCut (f : Format) (left stop pool name : ByteArray) (tag : Nat)
    (xs ys : List WordRow) (clean : 0 ∉ name.data)
    (start : left.size = xs.length*(2*f.width)) (length : stop.size = ys.length*(2*f.width))
    (live : ∀ r ∈ xs, r.1 ≠ 0) (cells : ∀ j (hj : j < xs.length), cellAt f left j = .ok xs[j])
    (parsed : wordsIn f stop = .ok ys) (active : tag ≠ 0) (bounded : tag < 2^32)
    (width : (StringPool.internAt pool 0 name clean).index < 256^f.width) :
    let c := StringPool.internAt pool 0 name clean
    (nameIndex 0 name).run pool = .ok (c.index,c.bytes) ∧
    wordsIn f (left ++ prefixBytes f [(tag,c.index)] stop) = .ok (xs ++ (tag,c.index)::ys) ∧
    StringPool.lookup c.bytes c.index = .ok name ∧
    ∀ i old, StringPool.lookup pool i = .ok old → StringPool.lookup c.bytes i = .ok old := by
  let c := StringPool.internAt pool 0 name clean
  let suffix := prefixBytes f [(tag,c.index)] stop
  let added := (tag,c.index)::ys
  have span : suffix.size = added.length*(2*f.width) := by
    simp [suffix,added,prefix_size,length,Nat.succ_mul]; omega
  have h := join_read f left suffix .empty xs added (xs.length+added.length) start span
    (by simp [start,span,Nat.add_mul]) (by omega) live cells (prefixedRead f stop _ _ bounded active width parsed)
  refine ⟨by simp [nameIndex,clean,StateT.run],by simpa [suffix,added,c] using h,c.reads,?_⟩
  intro i old original
  obtain ⟨tail,extended⟩ := c.grows
  change StringPool.lookup c.bytes i = .ok old
  rw [extended]
  exact StringPool.retained pool tail original
end Editor.Dynamic
