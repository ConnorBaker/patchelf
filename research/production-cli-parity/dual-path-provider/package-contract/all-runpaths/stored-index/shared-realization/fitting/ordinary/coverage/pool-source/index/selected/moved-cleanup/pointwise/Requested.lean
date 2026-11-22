import RunBridge
open Patchelf Elf ClassView StoredNeeded I386Image MappedPathSet PoolSource
namespace Pointwise
def region (x : Nat) (o : ByteArray × Span) : Bool := o.2.pos≤x && x<o.2.pos+o.1.size
def blocked (rs : List Span) (x : Nat) : Bool := rs.any (fun r => r.pos≤x && x<r.pos+r.len)
def requested (os : Moved.Occurrences) (rs : List Span) (x : Nat) := os.any (region x) && !(blocked rs x)

theorem overlap (b : SourceReads.File) {os : Moved.Occurrences} (rs : List Span)
    (valid : ∀ o ∈ os, o.2.pos+o.1.size+1≤b.size ∧
      ∀ i : Fin o.1.size, b.byte (o.2.pos+i.val)=o.1[i.val]?) (x : Nat) :
    os.any (contains b rs x) = requested os rs x := by
  apply Bool.eq_iff_iff.mpr
  simp only [requested,Bool.and_eq_true,List.any_eq_true]
  constructor
  · rintro ⟨o,mem,h⟩
    simp only [contains,eligible,Bool.and_eq_true] at h
    have eq : o.2.pos+(x-o.2.pos)=x := by have a := of_decide_eq_true h.1.1;omega
    exact ⟨⟨o,mem,by simpa only [region,Bool.and_eq_true] using h.1⟩,by simpa only [blocked,eq] using h.2.2⟩
  · rintro ⟨⟨o,mem,h⟩,free⟩
    have ⟨bound,byte⟩ := valid o mem
    simp only [region,Bool.and_eq_true,decide_eq_true_eq] at h
    let i : Fin o.1.size := ⟨x-o.2.pos,by omega⟩
    have same := byte i
    have eq : o.2.pos+(x-o.2.pos)=x := by omega
    refine ⟨o,mem,?_⟩
    simp only [i,eq] at same
    simp [blocked] at free
    simp [contains,eligible,h.1,h.2,show x-o.2.pos<o.1.size by omega,eq,
      show x<b.size by omega,same]
    exact free

/-- Whole-site point action, including interior holes. -/
def realize (bs : ByteArray) (os : Moved.Occurrences) (rs : List Span) : ByteArray :=
  ⟨Array.ofFn fun i : Fin bs.size => if requested os rs i then 88 else bs[i.val]⟩

theorem computes (bs : ByteArray) {ws : Words} {os : Moved.Occurrences} {rs : List Span}
    (law : ∀ x, assigned ws x=if requested os rs x then some 88 else none) :
    emit bs ws=realize bs os rs := by
  apply ByteArray.ext_getElem
  · change (emit bs ws).size = (Array.ofFn _).size
    rw [Array.size_ofFn,emit_size]
  · intro i hi hj
    have orig : i<bs.size := by simpa using hi
    have h := PoolIndex.byte_image bs ws i
    simp only [PoolIndex.byte,law,getElem?_pos bs i orig,Option.map_some,getElem?_pos (emit bs ws) i hi] at h
    change _=(Array.ofFn _)[i]'hj
    rw [Array.getElem_ofFn,← Option.some.inj h]
    split <;> rfl
end Pointwise
