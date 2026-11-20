import Ordered
import Patchelf.Elf.ClassDynamicRows

namespace Patchelf.Research.ClassWrites
open Elf ClassView StoredNeeded

private theorem wordSize (w x : Nat) : (word w x).length = w := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih => simp [word, ih]

private theorem wordAt (w x i : Nat) (hi : i < w) :
    (word w x)[i]? = some ((x >>> (8*i)).toUInt8) := by
  induction w generalizing i x with
  | zero => omega
  | succ w ih =>
    cases i with
    | zero => simp [word]
    | succ i =>
      simp only [word, List.getElem?_cons_succ]
      rw [ih _ _ (by omega)]
      rw [show x/256 = x >>> 8 by rw [Nat.shiftRight_eq_div_pow],
        ← Nat.shiftRight_add, show 8*(i+1) = 8+8*i by omega]

private theorem encodedAt (f : Format) (w x i : Nat) (hi : i < w) :
    (encode f w x)[i]? = some ((x >>> (8 * f.digit w i)).toUInt8) := by
  change (digits f (word w x)).toArray[i]? = _
  rw [List.getElem?_toArray]
  cases h : f.msb
  · simpa [digits, Format.digit, h] using wordAt w x i hi
  · simp only [digits, Format.digit, h, if_true]
    rw [List.getElem?_reverse (show i < (word w x).length by rwa [wordSize]), wordSize]
    exact wordAt _ _ _ (by omega)

theorem putEncoded (f : Format) (b : ByteArray) (s : Schema) (base : Nat) (key : Slot) (value : Nat)
    (fit : Fits s base b.size key value) :
    ∃ out, f.put b s base key value = .ok out ∧
      (s.locate key base).bytes out = encode f (s.locate key base).len value := by
  obtain ⟨out, put, sz, _, atByte, _⟩ := scalar f b s base key value fit
  refine ⟨out, put, ?_⟩
  let c := s.locate key base
  change c.bytes out = encode f c.len value
  have bound : c.pos+c.len ≤ b.size := fit.2.1
  have size : (encode f c.len value).size = c.len := by
    change (digits f (word c.len value)).toArray.size = _
    cases h : f.msb <;> simp [digits,h,wordSize]
  apply ByteArray.ext_getElem
  · simp only [Span.bytes, ByteArray.size_extract, size]; omega
  · intro i left hi
    have lt : i < c.len := size ▸ hi
    have digitLt : f.digit c.len i < c.len := by unfold Format.digit; split <;> omega
    have inv : f.digit c.len (f.digit c.len i) = i := by unfold Format.digit; split <;> omega
    have get := atByte _ digitLt
    change out[c.pos+f.digit c.len (f.digit c.len i)]? = _ at get
    rw [inv] at get
    have rhs := encodedAt f c.len value i lt
    rw [getElem?_pos (encode f c.len value) i hi] at rhs
    rw [getElem?_pos out (c.pos+i) (show c.pos+i < out.size by omega)] at get
    exact (ByteArray.getElem_extract left).trans (Option.some.inj (get.trans rhs.symm))

/-- The checked field readback is exactly the direct word, on every schema. -/
theorem checkedPutWord (f : Format) (b : ByteArray) (s : Schema) (base : Nat) (key : Slot) (value : Nat) :
    let c := s.locate key base
    (f.put b s base key value).map c.bytes =
      (if c.len > 0 && c.within b.size && value < 256^c.len
       then .ok (encode f c.len value)
       else .error s!"value or location out of range for {repr key}") := by
  intro c
  by_cases good : (c.len > 0 && c.within b.size && value < 256^c.len) = true
  · obtain ⟨out, put, bytes⟩ := putEncoded f b s base key value
      (by simpa only [Fits, Span.within, Bool.and_eq_true, decide_eq_true_eq, and_assoc, c] using good)
    simp only [put, Except.map, good, ite_true, bytes, c]
  · simp only [Format.put, ← show c = s.locate key base from rfl, good]
    rfl

/-- Exact old SONAME staging, generalized to any section-header key. -/
def stagedField (v : View) (src : ByteArray) (i : Nat) (key : Slot) (value : Nat)
    (why : String) : Except String ByteArray := do
  let c := v.format.sectionTable.locate key (v.shBase i)
  need (v.sht.pos ≤ c.pos && c.pos+c.len ≤ v.sht.pos+v.sht.len) why
  let proposed ← v.format.put src v.format.sectionTable (v.shBase i) key value
  DynamicRows.write src [(c,c.bytes proposed)] (sectionFieldReads v c)

theorem stagedField_eq (v : View) (src : ByteArray) (i : Nat) (key : Slot) (value : Nat) (why : String) :
    stagedField v src i key value why = v.setSectionField src i key value why := by
  let c := v.format.sectionTable.locate key (v.shBase i)
  by_cases inside : (v.sht.pos ≤ c.pos && c.pos+c.len ≤ v.sht.pos+v.sht.len) = true
  · by_cases fits : (c.len > 0 && c.within src.size && value < 256^c.len) = true
    · obtain ⟨out, put, word⟩ := putEncoded v.format src v.format.sectionTable (v.shBase i) key value
        (by simpa only [Fits, Span.within, Bool.and_eq_true, decide_eq_true_eq, and_assoc, c] using fits)
      change c.bytes out = encode v.format c.len value at word
      by_cases licensed : Licensed src [(c,encode v.format c.len value)] (sectionFieldReads v c)
      all_goals
        simp only [stagedField,View.setSectionField,View.planSectionField,need,DynamicRows.write,
          ← show c = v.format.sectionTable.locate key (v.shBase i) from rfl,
          inside,fits,put,word,licensed,ite_true,dif_pos,
          bind,Except.bind,pure,Except.pure,SectionFieldPlan.output,SectionFieldPlan.words] <;> rfl
    · simp only [stagedField,View.setSectionField,View.planSectionField,need,Format.put,
        ← show c = v.format.sectionTable.locate key (v.shBase i) from rfl, inside,fits]
      rfl
  · simp only [stagedField,View.setSectionField,View.planSectionField,need,
      ← show c = v.format.sectionTable.locate key (v.shBase i) from rfl,inside]
    rfl

end Patchelf.Research.ClassWrites
#print axioms Patchelf.Research.ClassWrites.checkedPutWord
#print axioms Patchelf.Research.ClassWrites.stagedField_eq
