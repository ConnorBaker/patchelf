import Editor.Copy

namespace Editor.Header

/-- A package directory may elect a name pool of any section type. Only positive
    section ordinals contribute a name, and the last pool byte terminates every admitted suffix. -/
theorem copyAdmission_fromSource (src : ByteArray) (p s : TableSpec) (k off len : Nat)
    (program : tableSpec src true = .ok p) (sections : tableSpec src false = .ok s)
    (phEnd : p.pos + p.count*p.stride ≤ src.size) (hasSections : s.count ≠ 0)
    (shEnd : s.pos + s.count*s.stride ≤ src.size)
    (phWidth : p.stride = (format src).stride true) (shWidth : s.stride = (format src).stride false)
    (index : (format src).read src ((format src).pick 50 62) 2 = .ok k) (elects : k < s.count)
    (offset : (format src).read src (s.pos+k*s.stride+(format src).rowOffset false) (format src).width = .ok off)
    (length : (format src).read src (s.pos+k*s.stride+(format src).rowSize false) (format src).width = .ok len)
    (poolEnd : off+len ≤ src.size) (poolNonempty : len ≠ 0) (terminated : src[off+len-1]? = some 0)
    (names : ∀ i, i < s.count - 1 → ∃ n < len, (format src).read src (s.pos+(i+1)*s.stride) 4 = .ok n) :
    copyAdmission src = .ok () := by
  have start : off ≤ src.size := by omega
  have within : ∀ i, i < s.count-1 →
      (((format src).read src (s.pos+(i+1)*s.stride) 4).toOption.getD len) < len := by
    intro i hi
    obtain ⟨n,h,eq⟩ := names i hi
    rw [eq]; exact h
  have pw : (p.stride == (format src).stride true) = true := by simp [phWidth]
  have sw : (s.stride == (format src).stride false) = true := by simp [shWidth]
  simp [copyAdmission,program,sections,phEnd,hasSections,shEnd,pw,sw,index,elects,offset,length,
    start,poolEnd,poolNonempty,terminated,bind,Except.bind,pure,Except.pure]
  exact within

end Editor.Header
