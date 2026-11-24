import Editor.SymbolVersion
open Editor SymbolVersion

theorem selected_word (f : Header.Format) (before after : Reading) (n : ByteArray) (v : Nat)
    (names : List ByteArray) (requested : names.contains n = true) :
    let i := before.size*2
    f.read ((encode f (cleared (before ++ #[(n,v)] ++ after) names)).extract i (i+2)) 0 2 = .ok 1 := by
  dsimp only
  rw [encode_selected f before after n v names requested]
  have h : (encode f (cleared before names)).size = before.size*2 := by
    have size (v : Nat) : (f.encode v 2).data.size = 2 := f.size_encode _ _
    simp [encode,ByteArray.size,Array.size_flatMap,size,Function.comp_def,cleared,Array.map_const']
  rw [← h, show (encode f (cleared before names)).size+2 =
    (encode f (cleared before names) ++ f.encode 1 2).size by simp [f.size_encode],
    ByteArray.extract_append_size_left, ByteArray.extract_append_eq_right rfl (by simp)]
  simpa using f.read_encode .empty .empty 1 2
