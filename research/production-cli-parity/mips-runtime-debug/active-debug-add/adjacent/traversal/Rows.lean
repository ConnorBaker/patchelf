import RowFields
import RoomShape
namespace Patchelf.Elf.ClassView.DebugCapacityProof
open StoredNeeded
def originalTape (src : ByteArray) (ws : Words) (f : Format) (t original : Span) (old : Array (Nat × Nat))
    (read : f.rows src original = .ok old) (plan : f.placeRow src t old none 21 0 start = .ok ws)
    (size : original.len = (old.size+1)*f.dynamic.size)
    (wide : t = ⟨original.pos,original.len+f.dynamic.size⟩ ∧ t.within src.size = true)
    (lic : Licensed src ws []) : Except String (PLift (f.rows (emit src ws) t = .ok (ordered f old))) := do
  let null := cell f t (old.size+1)
  let ⟨frame⟩ ← demand (Licensed src ws [null]) "terminator protected by another write"
  return ⟨by
    have same : original.pos = t.pos := by rw [wide.1]
    have geometry := sourceExtent f original read
    have stride : 0 < f.dynamic.size := by cases f with | mk w m => cases w <;> cases m <;> decide
    have count : old.size < original.len / f.dynamic.size := by simp [size,Nat.mul_div_cancel _ stride]
    have whole : t.len % f.dynamic.size = 0 := by
      rw [wide.1]; simp [geometry.2]
    obtain ⟨sp,hd,tail⟩ := placeMembers _ _ _ _ _ _ plan
    unfold Format.checkSpare need at sp
    dsimp only at sp
    split at sp <;> try contradiction
    rename_i good
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at good
    have oldFields := originalFields f src original old read geometry.1 geometry.2 count (same ▸ good.1.1.1.2)
    have last : f.field (emit src ws) f.dynamic null.pos .tag = 0 := by
      rw [fieldAt f _ null rfl,emit_read frame (List.mem_singleton_self _),←fieldAt f src null rfl]
      exact good.1.2
    have atWord {i : Nat} {b : ByteArray} (mem : (cell f t i,b) ∈ ws) (k : Slot) :
        f.field (emit src ws) f.dynamic (cell f t i).pos k = f.field b f.dynamic 0 k := by
      rw [fieldAt f _ _ rfl,emit_word lic mem]
    apply CompactProof.decode_rows
    · simpa using wide.2
    · exact whole
    · simpa [ordered,Nat.add_comm] using good.1.1.1.1
    · intro ⟨i,hi⟩
      cases i with
      | zero =>
        obtain ⟨⟨s,b⟩,h,mem⟩ := hd
        obtain ⟨rfl,tag,val⟩ := headFields h
        have m : (cell f t 0,b) ∈ ws := by simpa [cell] using mem
        simpa [ordered,cell] using And.intro (by decide : 21 ≠ 0)
          (And.intro ((atWord m .tag).trans tag) ((atWord m .value).trans val))
      | succ i =>
        have hi : i < old.size := by simp [ordered] at hi; omega
        obtain ⟨b,hb,mem⟩ := tail i hi
        have valid := oldFields ⟨i,hi⟩
        simp only [same] at valid
        have source k := fieldAt f src (cell f t i) rfl k
        unfold copied at hb
        simp only [getElem!_pos old i hi] at hb
        have tag : f.field ((cell f t i).bytes src) f.dynamic 0 .tag = old[i].1 :=
          (source .tag).symm.trans valid.2.1
        have val : f.field ((cell f t i).bytes src) f.dynamic 0 .value = old[i].2 :=
          (source .value).symm.trans valid.2.2
        have slot (j : Fin (ordered f old).size) (sameIndex : j.val = i+1) :
            (ordered f old)[j] = (old[i].1,
              if old[i].1 == 0x70000035 then (old[i].2+256^f.word-f.dynamic.size)%256^f.word else old[i].2) := by
          change (ordered f old)[j.val] = _
          simp [ordered,sameIndex]
        rw [slot _ rfl]
        split at hb
        · rename_i rel
          exact ⟨valid.1,(atWord mem .tag).trans (by simpa using (putRead hb .tag).trans (by simpa using tag)),
            by rw [if_pos rel]; exact (atWord mem .value).trans (by simpa using putRead hb .value)⟩
        · rename_i abs
          obtain rfl := Except.ok.inj hb
          exact ⟨valid.1,(atWord mem .tag).trans tag,by rw [if_neg abs]; exact (atWord mem .value).trans val⟩
    · simpa [ordered,Nat.add_comm,null,cell] using last⟩
end Patchelf.Elf.ClassView.DebugCapacityProof
