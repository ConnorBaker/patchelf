import Editor.DynamicPrefixProof
open Editor Header Editor.Dynamic
namespace TerminalRow

/-- Write the new row and move the source terminal including its operand. -/
def write (src : ByteArray) (pos index : Nat) :=
  let f := format src
  let raw := prefixBytes f [(29,index)] (src.extract pos (pos+2*f.width))
  raw.copySlice 0 src pos raw.size

/-- At the original stop ordinal, the actual checked inserter emits the exact
    file of the numeric theorem whenever the original subscribers license its writes. -/
theorem atStop (src : ByteArray) (ps ss : Array Entry) (d : Entry) (xs : List WordRow)
    (term index : Nat) (worlds : Option (List Nat))
    (ok : prefixPermission src ps ss d (xs++[(0,term)]) [(29,index)]
      (prefixPayload src d (xs++[(0,term)]) [(29,index)] xs.length) worlds xs.length = .ok ()) :
    insertPrefix src ps ss d (xs++[(0,term)]) [(29,index)] worlds xs.length =
      .ok (write src (d.file.pos+xs.length*(2*(format src).width)) index) := by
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
    (cells : ∀ j (hj : j < xs.length), cellAt f left j = .ok xs[j]) (stop : cellAt f slot 0 = .ok (0,term)) :
    prefixWords src = .ok (xs++[(0,term)]) ∧
    prefixWords (write src (pre++left).size index) = .ok (xs++[(29,index),(0,term)]) ∧
    ∀ worlds, prefixPermission src t.2 s.table.2 s.entry (xs++[(0,term)]) [(29,index)]
      (prefixPayload src s.entry (xs++[(0,term)]) [(29,index)] xs.length) worlds xs.length = .ok () →
      insertPrefix src t.2 s.table.2 s.entry (xs++[(0,term)]) [(29,index)] worlds xs.length =
        .ok (write src (pre++left).size index) := by
  let row := f.encode 29 f.width ++ f.encode index f.width
  have rs : row.size = 2*f.width := by simp [row,encode_size,Nat.two_mul]
  have wire : cellAt f row 0 = .ok (29,index) := wireFits _ _ _ (by decide) fits
  have stopped : wordsIn f slot = .ok [(0,term)] := by
    rw [words_of_scan f _ 1 (by simpa using width),scanWords,stop]; rfl
  obtain ⟨original,fresh,wrote,slice⟩ := splice_file pre left slot spare tail post row src s t f xs [(0,term)]
    (29,index) n file fmt start (by simpa using width) rs (space.trans width) whole (by simp; omega)
    area named site apart free active cells stopped (by simp) wire
  have output : write src (pre++left).size index = (pre++left)++(row++slot)++(tail++post) := by
    simpa only [write,fmt,←width,slice,prefixBytes,List.foldl_cons,List.foldl_nil,ByteArray.empty_append,row] using wrote
  refine ⟨original,output ▸ fresh,?_⟩
  intro worlds permission
  rw [atStop src t.2 s.table.2 s.entry xs term index worlds permission,fmt]
  simp only [area,ByteArray.size_append,start]
end TerminalRow
