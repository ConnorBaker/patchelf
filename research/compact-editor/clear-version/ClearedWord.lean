import Editor.SymbolVersion
open Editor
open SymbolVersion

private theorem encode_size (f : Header.Format) (rs : Reading) : (encode f rs).size = rs.size*2 := by
  rcases f with ⟨_,b⟩
  cases b <;> simp [encode,ByteArray.size,Array.size_flatMap,Header.Format.encode,Header.le,Array.map_const']
private theorem read_one (f : Header.Format) : f.read (f.encode 1 2) 0 2 = .ok 1 := by
  rcases f with ⟨w,b⟩; cases w <;> cases b <;> cbv
theorem selected_word (f : Header.Format) (before after : Reading) (n : ByteArray) (v : Nat)
    (names : List ByteArray) (requested : names.contains n = true) :
    let i := before.size*2
    f.read ((encode f (cleared (before ++ #[(n,v)] ++ after) names)).extract i (i+2)) 0 2 = .ok 1 := by
  dsimp only
  rw [encode_selected f before after n v names requested,ByteArray.append_assoc]
  have h : (encode f (cleared before names)).size = before.size * 2 := by simp [encode_size,cleared]
  rw [← h]
  rw [show (encode f (cleared before names)).size = (encode f (cleared before names)).size+0 from rfl,
    ByteArray.extract_append_size_add (i:=0) (j:=2),ByteArray.extract_append_eq_left]
  · exact read_one f
  · rcases f with ⟨_,b⟩; cases b <;> simp [ByteArray.size,Header.Format.encode,Header.le]
