import Editor.Copy

namespace Editor.Header

/-- The copy consumer follows the original directory descriptors and the selected name table. -/
def CopySource (src : ByteArray) : Prop :=
  let f := format src
  ∃ (p s : TableSpec) (k off len : Nat),
    tableSpec src true = .ok p ∧ tableSpec src false = .ok s ∧
    p.pos+p.count*p.stride ≤ src.size ∧ s.count ≠ 0 ∧ s.pos+s.count*s.stride ≤ src.size ∧
    p.stride = f.stride true ∧ s.stride = f.stride false ∧
    f.read src (f.pick 50 62) 2 = .ok k ∧ k < s.count ∧
    f.read src (s.pos+k*s.stride+f.rowOffset false) f.width = .ok off ∧
    f.read src (s.pos+k*s.stride+f.rowSize false) f.width = .ok len ∧
    off+len ≤ src.size ∧ len ≠ 0 ∧ src[off+len-1]? = some 0 ∧
    ∀ i, i < s.count-1 → ∃ n < len, f.read src (s.pos+(i+1)*s.stride) 4 = .ok n

theorem CopySource.admitted (source : CopySource src) : copyAdmission src = .ok () := by
  obtain ⟨p,s,k,off,len,program,sections,pEnd,sCount,sEnd,pw,sw,index,kFits,offset,size,pool,nonzero,last,names⟩ := source
  have start : off ≤ src.size := by omega
  have bounded : ∀ i, i < s.count-1 → (((format src).read src (s.pos+(i+1)*s.stride) 4).toOption.getD len) < len := by
    intro i hi
    obtain ⟨n,hn,read⟩ := names i hi
    rw [read]; exact hn
  have fitsP : (p.stride == (format src).stride true) = true := by simp [pw]
  have fitsS : (s.stride == (format src).stride false) = true := by simp [sw]
  simp [copyAdmission,program,sections,pEnd,sCount,sEnd,fitsP,fitsS,index,kFits,offset,size,start,pool,nonzero,last,
        bind,Except.bind,pure,Except.pure]
  exact bounded

end Editor.Header
