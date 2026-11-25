import VersionFields
import Editor.DynamicWire

open Editor Header

namespace FinalizerStorage

/-- Write extents alone can establish retention, including on a copied LOAD. -/
private theorem frame (src : ByteArray) (ws : Writes) (a : Area) (room : a.stop ≤ src.size)
    (apart : ∀ w ∈ ws, w.1+w.2.size ≤ a.pos ∨ a.stop ≤ w.1) :
    a.bytes (emit src ws) = a.bytes src := by
  apply OldStorage.emit_keeps src ws [a] a _ (by simp) room
  simp only [preserves,List.all_eq_true,List.mem_singleton,forall_eq]
  intro ⟨p,b⟩ h
  simp only [Bool.or_eq_true,decide_eq_true_eq]
  left
  change min (p+b.size) a.stop ≤ max p a.pos
  rcases apart (p,b) h with left | right <;> dsimp at * <;> omega

private theorem decode (x : Nat) (fits : x < 256^8) :
    word ((⟨true,false⟩ : Format).encode x 8) 0 8 = .ok x := by
  simp [word,Dynamic.encode_size,Std.Legacy.Range.forIn_eq_forIn_range',List.range'_succ,pure,Except.pure]
  simp (disch := simp [Dynamic.encode_size]) only [ByteArray.getElem_eq_getElem_data]
  simp [Format.encode,le,Nat.shiftRight_eq_div_pow,Nat.toUInt8,UInt8.toNat_ofNat']
  omega

/-- The backing store and write order used by FirstRunpath.realize. -/
def backing (src : ByteArray) (page stop next : Nat) :=
  src ++ ⟨Array.replicate (next-src.size) 0⟩ ++ src.extract page stop

/-- The old file range is copied after EOF. One inserted word is assigned before
    that range. All other writes are checked only against the positions they touch. -/
theorem storage (src : ByteArray) (page stop next arr len va legacy : Nat) (before after : Writes)
    (nextFree : src.size ≤ next) (source : stop ≤ src.size) (prefixRoom : page+8 ≤ arr)
    (inside : arr+len ≤ stop) (addressRoom : 8 ≤ va) (wordFits : legacy < 256^8)
    (early : ∀ w ∈ before, w.1+w.2.size ≤ next-page+arr ∨ next-page+arr+len ≤ w.1)
    (late : ∀ w ∈ after, w.1+w.2.size ≤ next-page+arr-8 ∨ next-page+arr+len ≤ w.1) :
    let p := next-page+arr
    let f : Format := ⟨true,false⟩
    let out := emit (backing src page stop next) (before ++ f.putWord (p-8) 0 legacy :: after)
    word (out.extract (p-8) p) 0 8 = .ok legacy ∧
    out.extract p (p+len) = src.extract arr (arr+len) ∧
    ∀ i, va-8+8*(i+1) = va+8*i := by
  dsimp only
  let base := backing src page stop next
  let p := next-page+arr
  let b := emit base before
  let f : Format := ⟨true,false⟩
  let raw := f.encode legacy 8
  have width : raw.size = 8 := Dynamic.encode_size _ _ _
  have hpad : (src ++ (⟨Array.replicate (next-src.size) 0⟩ : ByteArray)).size = next := by
    rw [ByteArray.size_append]
    change src.size + (Array.replicate (next-src.size) (0 : UInt8)).size = next
    rw [Array.size_replicate]; omega
  have available : p+len ≤ base.size := by
    simp only [base,backing,ByteArray.size_append,hpad,ByteArray.size_extract] at *
    dsimp [p]; omega
  have original : base.extract p (p+len) = src.extract arr (arr+len) := by
    change (_ ++ src.extract page stop).extract _ _ = _
    rw [show p = next+(arr-page) by dsimp [p]; omega,
      show next+(arr-page)+len = next+(arr+len-page) by omega,
      ByteArray.extract_append_size_add' hpad.symm,ByteArray.extract_extract]
    congr 1 <;> omega
  have enough := Fit.emit_grows base before
  have fits : p-8+raw.size ≤ b.size := by dsimp [b]; omega
  obtain ⟨pre,old,post,hpre,hold,_,hnew⟩ := splitWrite b raw (p-8) fits
  let one := raw.copySlice 0 b (p-8) raw.size
  have oneEq : emit base (before ++ [f.putWord (p-8) 0 legacy]) = one := by
    simp [emit,List.foldl_append,Format.putWord,one,raw,b,f,Format.width,Format.pick]
  have oneSize := Fit.emit_grows base (before ++ [f.putWord (p-8) 0 legacy])
  rw [oneEq] at oneSize
  have head := frame one after ⟨p-8,8⟩ (by dsimp [Area.stop]; omega)
    (fun w hw => (late w hw).imp_right (by dsimp [Area.stop]; omega))
  have tail := frame base (before ++ [f.putWord (p-8) 0 legacy] ++ after) ⟨p,len⟩ available (by
    intro w hw
    simp only [List.mem_append,List.mem_singleton] at hw
    rcases hw with (h|rfl)|h
    · exact early _ h
    · left; change p-8+0+(f.encode legacy 8).size ≤ p; change p-8+0+raw.size ≤ p; omega
    · exact (late w h).imp_left (by dsimp [p]; omega))
  have assembled : emit base (before ++ [f.putWord (p-8) 0 legacy] ++ after) = emit one after := by
    rw [←oneEq]; simp [emit,List.foldl_append]
  have hstop : p-8+8 = p := by dsimp [p]; omega
  have result : emit base (before ++ f.putWord (p-8) 0 legacy :: after) =
      emit base (before ++ [f.putWord (p-8) 0 legacy] ++ after) := by simp
  change word ((emit base _).extract (p-8) p) 0 8 = .ok legacy ∧ (emit base _).extract p (p+len) = _ ∧ _
  rw [result]
  refine ⟨?_,tail.trans original,fun i => by omega⟩
  rw [assembled]
  change (emit one after).extract (p-8) (p-8+8) = one.extract (p-8) (p-8+8) at head
  rw [hstop] at head
  rw [head,show one = pre ++ raw ++ post from hnew.symm,←hpre]
  rw [show p = (pre++raw).size by simp [hpre,width,hstop],
    ByteArray.extract_append_size_left,ByteArray.extract_append_eq_right rfl (by simp)]
  exact decode legacy wordFits

end FinalizerStorage
