import NeedAux
namespace Patchelf.Research.NeedCanonical
open Elf

private theorem header_bytes (r : Verneed) (b : Bool) :
    (header r b).write = (header r b).writeHeader ++ auxBytes r.aux := rfl

private theorem header_width (r : Verneed) (b : Bool) :
    (header r b).write.size = 16*(1+r.aux.size) := by
  rw [header_bytes,ByteArray.size_append,NeedRecord.header_size,auxBytes_size]
  omega

private theorem read_record (r : Verneed) (b : Bool) (fit : r.aux.size < 65536) (pre post : ByteArray) :
    Decode.decodeVerneed (pre ++ (header r b).write ++ post) pre.size = header r b := by
  let n := header r b
  have h := NeedRecord.header_at pre (auxBytes r.aux ++ post) n
  rw [header_bytes]
  simp only [ByteArray.append_assoc] at h ⊢
  rw [h]
  have count : n.vn_cnt.toNat = r.aux.size := by
    change r.aux.size % 65536 = r.aux.size
    exact Nat.mod_eq_of_lt fit
  rw [count]
  by_cases empty : r.aux.isEmpty = true
  · have z : r.aux = #[] := Array.isEmpty_iff.mp empty
    have ca : n.aux = #[] := by change canonicalAux r.aux = #[]; simp [z,canonicalAux,materialize]
    have count0 : r.aux.size = 0 := by simp [z]
    rw [count0]
    change { n with aux := #[] } = n
    rw [← ca]
  · have addr : n.vn_aux.toNat = 16 := by simp [n,header,empty]
    have aux := readAux (pre ++ n.writeHeader) post r.aux
    simp only [ByteArray.size_append,NeedRecord.header_size,ByteArray.append_assoc] at aux
    rw [addr,aux]
    rfl

private theorem materialized_member (f : α → Bool → β) {xs : List α} (z : β)
    (hz : z ∈ materialize f xs) : ∃ x ∈ xs, ∃ b, z = f x b := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp hz with h | h
    · exact ⟨x,by simp,_,h⟩
    · obtain ⟨y,hy,b,e⟩ := ih h
      exact ⟨y,List.mem_cons_of_mem _ hy,b,e⟩

theorem decode_payload (rows : Array Verneed) (fit : Fits rows) (pre post : ByteArray)
    (fuel : Nat) (bound : rows.size ≤ fuel) (empty : rows.size = 0 → fuel = 0) :
    Decode.decodeVerneedChain (pre ++ payload rows ++ post) pre.size fuel = layout rows := by
  rw [payload,writeArray_pack]
  unfold Decode.decodeVerneedChain
  refine Eq.trans ?_ Array.toArray_toList
  apply Decode.decodeChain_packed
  · intro n hn a b
    obtain ⟨r,mem,k,rfl⟩ := materialized_member header n (by simpa [layout] using hn)
    exact read_record r k (fit r (by simpa using mem)) a b
  · simp only [layout,List.toList_toArray]
    apply materialized_links
    · intros; rfl
    · intro r hr
      have hf := fit r (by simpa using hr)
      have m : 16*(1+r.aux.size) < 4294967296 := by omega
      have width : (header r true).vn_next.toNat = 16*(1+r.aux.size) := by
        change (16*(1+r.aux.size)) % 4294967296 = _
        exact Nat.mod_eq_of_lt m
      exact ⟨fun z => by rw [z] at width; simp at width; omega, width.trans (header_width r true).symm⟩
  · simpa [layout] using bound
  · intro z; apply empty; simpa [layout] using congrArg List.length z

theorem decode_section (rows : Array Verneed) (fit : Fits rows) :
    Decode.decodeVerneedChain (payload rows) 0 ((payload rows).size / 16) = layout rows := by
  have lower : ∀ xs : List Verneed, 16*xs.length ≤ (Decode.pack Verneed.write (materialize header xs)).size := by
    intro xs; induction xs with
    | nil => simp [Decode.pack,materialize]
    | cons r rs ih =>
      simp only [materialize,Decode.pack,ByteArray.size_append,header_width,List.length_cons]
      omega
  have size := lower rows.toList
  simp only [Array.length_toList] at size
  have pos : rows.size ≤ (payload rows).size / 16 := by
    rw [payload,writeArray_pack]; simp only [layout,List.toList_toArray]; omega
  have none (h : rows.size = 0) : (payload rows).size / 16 = 0 := by
    have z := Array.size_eq_zero_iff.mp h
    simp [z,payload,layout,materialize,writeArray]
  simpa using decode_payload rows fit ByteArray.empty ByteArray.empty _ pos none

theorem layout_meaning (rows : Array Verneed) : (layout rows).map meaning = rows.map meaning := by
  apply Array.toList_inj.mp
  simpa only [Array.toList_map,layout,List.toList_toArray] using
    map_materialize header meaning meaning (fun r b => by simp [meaning,header,aux_meaning]) rows.toList
end Patchelf.Research.NeedCanonical
