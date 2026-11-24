import Editor.DynamicPrefixProof
import Batteries.Tactic.OpenPrivate
open Editor Editor.Header
namespace Editor.Dynamic
open private scan_frame cell_left cell_right from Editor.DynamicPrefixProof
open private require from Editor.Dynamic

/-- A successful original stopped reading suffices to predict a one-record
    prefix on the actual complete table body, including arbitrary post-NULL bytes. -/
theorem prefixedRead (f : Format) (body : ByteArray) (tag value : Nat)
    (bounded : tag < 2^32) (nonzero : tag ≠ 0) (width : value < 256^f.width)
    (parsed : wordsIn f body = .ok old) :
    wordsIn f (prefixBytes f [(tag,value)] body) = .ok ((tag,value)::old) := by
  let stride := 2*f.width
  let n := body.size/stride
  have align : body.size % stride = 0 := by
    by_cases h : body.size % (2*f.width) = 0
    · exact h
    · simp [wordsIn,require,h,bind,Except.bind] at parsed
  have size : body.size = n*stride := (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero align)).symm
  let row := f.encode tag f.width ++ f.encode value f.width
  have one : row.size = 1*stride := by simp [row,stride,encode_size]; omega
  have full : (row++body).size = (n+1)*stride := by simp only [ByteArray.size_append,one,size,Nat.add_mul,Nat.add_comm]
  rw [words_of_scan f body n size] at parsed
  have shifted := scan_frame f body (row++body) n n 0 1 [] [(tag,value)] old parsed (by omega)
    (fun k _ => by simpa using cell_right f row body 1 k one)
  have first := cell_left f row body 0 (by simp [one,stride])
  change cellAt f (row++body) 0 = cellAt f row 0 at first
  have decoded := first.trans (wireFits f tag value bounded width)
  have packed : prefixBytes f [(tag,value)] body = row++body := by simp [prefixBytes,row]
  rw [packed,words_of_scan f (row++body) (n+1) full,scanWords,decoded]
  simpa [nonzero,bind,Except.bind] using shifted
end Editor.Dynamic
