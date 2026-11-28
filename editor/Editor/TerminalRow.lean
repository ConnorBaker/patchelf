import Editor.DynamicPrefixProof
open Editor Header Editor.Dynamic
namespace TerminalRow

/-- Write the new row and move the source terminal including its operand. -/
def write (src : ByteArray) (pos index : Nat) (tag : Nat := 29) :=
  let f := format src
  let raw := prefixBytes f [(tag,index)] (src.extract pos (pos+2*f.width))
  raw.copySlice 0 src pos raw.size

/-- An original file range disjoint from the two occupied cells reads the same bytes. -/
theorem write_away (src : ByteArray) (pos index tag : Nat) (a : Area)
    (room : pos+4*(format src).width ≤ src.size)
    (apart : a.stop ≤ pos ∨ pos+4*(format src).width ≤ a.pos) :
    a.bytes (write src pos index tag) = a.bytes src := by
  let f := format src
  let raw := prefixBytes f [(tag,index)] (src.extract pos (pos+2*f.width))
  have size : raw.size = 4*f.width := by simp [raw,f,prefixBytes,encode_size,ByteArray.size_extract]; omega
  obtain ⟨pre,old,post,start,width,source,emitted⟩ := splitWrite src raw pos (by simpa only [size] using room)
  change a.bytes (raw.copySlice 0 src pos raw.size) = a.bytes src
  rw [← emitted, ← source]
  exact a.bytes_replace pre old raw post width.symm (by simpa only [start,width,size] using apart)

/-- At the original stop ordinal, the actual checked inserter emits the exact
    file of the numeric theorem whenever the original subscribers license its writes. -/
theorem atStop (src : ByteArray) (ps ss : Array Entry) (d : Entry) (xs : List WordRow)
    (term index : Nat) (worlds : Option (List Nat)) {tag : Nat}
    (ok : prefixPermission src ps ss d (xs++[(0,term)]) [(tag,index)]
      (prefixPayload src d (xs++[(0,term)]) [(tag,index)] xs.length) worlds xs.length = .ok ()) :
    insertPrefix src ps ss d (xs++[(0,term)]) [(tag,index)] worlds xs.length =
      .ok (write src (d.file.pos+xs.length*(2*(format src).width)) index tag) := by
  rw [insertPrefix,ok]
  simp [write,prefixPayload,bind,Except.bind,pure,Except.pure,Nat.succ_mul,Nat.add_assoc]

end TerminalRow
