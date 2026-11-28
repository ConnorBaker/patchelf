open Editor
theorem gnu_observe_of_suffix (f : Header.Format) (raw : ByteArray) (names changed : Array ByteArray)
    (head : f.read raw 4 4 = .ok first) (size : names.size = changed.size)
    (equal : (names.extract first names.size).map SymbolHash.gnuHash =
       (changed.extract first changed.size).map SymbolHash.gnuHash) :
    SymbolHash.observe f true raw names = SymbolHash.observe f true raw changed := by
  have same : SymbolHash.gnuTable f raw names = SymbolHash.gnuTable f raw changed := by
    unfold SymbolHash.gnuTable
    simp only [head,bind,Except.bind,size] at *
    simp only [equal]
  unfold SymbolHash.observe
  simp only [ite_true,same]
