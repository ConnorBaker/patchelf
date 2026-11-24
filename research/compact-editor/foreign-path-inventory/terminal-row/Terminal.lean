import Editor.DynamicPrefixProof
import Batteries.Tactic.OpenPrivate
import Wire
open Editor Header Editor.Dynamic
open private scan_list cell_left at_cell words_of_scan middle write_middle prefix_frame from Editor.DynamicPrefixProof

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

private theorem stopped (f : Format) (left slot tail : ByteArray) (xs : List WordRow) (term n : Nat)
    (start : left.size = xs.length*(2*f.width)) (width : slot.size = 2*f.width)
    (whole : (left++slot++tail).size = n*(2*f.width)) (room : xs.length < n)
    (active : ∀ r ∈ xs, r.1 ≠ 0) (cells : ∀ j (hj : j < xs.length), cellAt f left j = .ok xs[j])
    (stop : cellAt f slot 0 = .ok (0,term)) :
    wordsIn f (left++slot++tail) = .ok (xs++[(0,term)]) := by
  rw [words_of_scan f _ n whole]
  apply scan_list _ _ xs term n 0 [] room active
  · intro j hj
    rw [Nat.zero_add,ByteArray.append_assoc,cell_left _ left _ j (start ▸ Nat.mul_le_mul_right _ hj)]
    exact cells j hj
  · rw [Nat.zero_add,at_cell f left slot tail xs.length start width,stop]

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
  have es (v : Nat) : (f.encode v f.width).size = f.width := by simp [Format.encode,le]; split <;> simp [ByteArray.size]
  have rs : row.size = 2*f.width := by simp [row,es,Nat.two_mul]
  have eqn : (row++slot).size = (slot++spare).size := by simp [rs,space,width]
  have frame := prefix_frame (pre++left) (slot++spare) (row++slot) (tail++post) s t eqn
    (file ▸ free) (file ▸ named) (file ▸ site) apart
  have slices (v w : ByteArray) (vw : (v++w).size = (slot++spare).size) :
      s.entry.file.bytes ((pre++left)++(v++w)++(tail++post)) = left++v++w++tail := by
    have total : (left++slot++spare++tail).size = (left++v++w++tail).size := by
      simp only [ByteArray.size_append] at vw ⊢; omega
    rw [area,total]
    simpa only [Area.bytes,Area.stop,ByteArray.append_assoc] using middle pre (left++v++w++tail) post
  have hs : src.extract (pre++left).size ((pre++left).size+2*f.width) = slot := by
    rw [file,←width]; simpa only [ByteArray.append_assoc] using middle (pre++left) slot (spare++(tail++post))
  have wrote : write src (pre++left).size index = (pre++left)++(row++slot)++(tail++post) := by
    rw [write,fmt,hs]; simp only [prefixBytes,List.foldl_cons,List.foldl_nil,ByteArray.empty_append]
    rw [file]; exact write_middle _ _ _ _ eqn
  refine ⟨?_,?_,?_⟩
  · simp only [prefixWords,site,bind,Except.bind,fmt]; rw [file,slices slot spare rfl]
    simpa only [ByteArray.append_assoc] using stopped f left slot (spare++tail) xs term n start width
      (by simpa only [ByteArray.append_assoc] using whole) (by omega) active cells stop
  · rw [wrote]; simp only [prefixWords,frame.1,bind,Except.bind,frame.2,←file,fmt,slices row slot eqn]
    rw [show xs++[(29,index),(0,term)] = (xs++[(29,index)])++[(0,term)] by simp]
    apply stopped f (left++row) slot tail _ term n
    · simp [start,rs,Nat.succ_mul]
    · exact width
    · simpa [ByteArray.size_append,rs,width,space] using whole
    · simpa using room
    · intro r h; rcases List.mem_append.mp h with old | last
      · exact active r old
      · obtain rfl := List.mem_singleton.mp last; exact (by decide : (29 : Nat) ≠ 0)
    · intro j hj
      by_cases before : j < xs.length
      · rw [List.getElem_append_left before,cell_left _ left row j (start ▸ Nat.mul_le_mul_right _ before)]
        exact cells j before
      · obtain rfl : j = xs.length := by simp at hj; omega
        have atRow := at_cell f left row .empty xs.length start rs
        have tag : 29 < 256^f.width := by rcases f with ⟨w,b⟩; cases w <;> cases b <;> decide
        simpa [row,wire_pair,Nat.mod_eq_of_lt tag,Nat.mod_eq_of_lt fits,List.getElem_append_right] using atRow
    · exact stop
  · intro worlds permission
    rw [atStop src t.2 s.table.2 s.entry xs term index worlds permission,fmt]
    simp only [area,ByteArray.size_append,start]
end TerminalRow
