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

/-- The selected named and mapped DYNAMIC table keeps every old ordinal. -/
theorem insert (pre left slot spare tail post : ByteArray) (s : Section.Site) (t : Section.Table)
    (xs : List WordRow) (term n index : Nat) (src : ByteArray)
    (file : src = (pre++left)++(slot++spare)++(tail++post)) (f : Format) (fmt : format src = f)
    (start : left.size = xs.length*(2*f.width)) (width : slot.size = 2*f.width) (space : spare.size = slot.size)
    (whole : (left++slot++spare++tail).size = n*(2*f.width)) (room : xs.length+1 < n)
    (area : s.entry.file = ⟨pre.size,(left++slot++spare++tail).size⟩)
    (named : Section.site src ".dynamic".toUTF8 = .ok s) (site : prefixSite src = .ok (s,t))
    (apart : s.names.stop ≤ (pre++left).size ∨ (pre++left).size+(slot++spare).size ≤ s.names.pos)
    (free : directoryFree src (pre++left).size (slot++spare).size)
    (fits : index < 256^f.width) (active : ∀ r ∈ xs, r.1 ≠ 0)
    (cells : ∀ j (hj : j < xs.length), cellAt f left j = .ok xs[j]) (stop : cellAt f slot 0 = .ok (0,term))
    (tag : Nat := 29) (live : tag ≠ 0 := by decide) (fitsTag : tag < 256^f.width := by exact Nat.lt_of_lt_of_le (by decide) (word_bound _)) :
    prefixWords src = .ok (xs++[(0,term)]) ∧
    prefixWords (write src (pre++left).size index tag) = .ok (xs++[(tag,index),(0,term)]) ∧
    ∀ worlds, prefixPermission src t.2 s.table.2 s.entry (xs++[(0,term)]) [(tag,index)]
      (prefixPayload src s.entry (xs++[(0,term)]) [(tag,index)] xs.length) worlds xs.length = .ok () →
      insertPrefix src t.2 s.table.2 s.entry (xs++[(0,term)]) [(tag,index)] worlds xs.length =
        .ok (write src (pre++left).size index tag) := by
  let row := f.encode tag f.width ++ f.encode index f.width
  have rs : row.size = 2*f.width := by simp [row,encode_size,Nat.two_mul]
  have wire : cellAt f row 0 = .ok (tag,index) := by
    simp [row,wire_pair,Nat.mod_eq_of_lt fitsTag,Nat.mod_eq_of_lt fits]
  have stopped : wordsIn f slot = .ok [(0,term)] := by
    rw [words_of_scan f _ 1 (by simpa using width),scanWords,stop]; rfl
  obtain ⟨original,fresh,wrote,slice⟩ := splice_file pre left slot spare tail post row src s t f xs [(0,term)]
    (tag,index) n file fmt start (by simpa using width) rs (space.trans width) whole (by simp; omega)
    area named site apart free active cells stopped live wire
  have output : write src (pre++left).size index tag = (pre++left)++(row++slot)++(tail++post) := by
    simpa only [write,fmt,←width,slice,prefixBytes,List.foldl_cons,List.foldl_nil,ByteArray.empty_append,row] using wrote
  refine ⟨original,output ▸ fresh,?_⟩
  intro worlds permission
  rw [atStop src t.2 s.table.2 s.entry xs term index worlds permission,fmt]
  simp only [area,ByteArray.size_append,start]
end TerminalRow
