import Patchelf.CLI.Maps
import Init.Data.Range.Lemmas
namespace Patchelf.Research.ProductionRemoval
open Elf CLI

private theorem runIndices {β ε : Type} (start count : Nat) (st : Nat → β) (out : β)
    (f : (i : Nat) → i ∈ List.range' start (count+1) → β → Except ε (ForInStep β))
    (go : ∀ i h, i < start+count → f i h (st i) = .ok (.yield (st (i+1))))
    (stop : ∀ h, f (start+count) h (st (start+count)) = .ok (.done out)) :
    forIn' (List.range' start (count+1)) (st start) f = .ok out := by
  induction count generalizing start with
  | zero =>
    simp only [Nat.add_zero] at stop
    simp only [List.range'_succ] at *
    rw [List.forIn'_cons]
    rw [stop (by simp)]
    rfl
  | succ count ih =>
    simp only [List.range'_succ] at *
    rw [List.forIn'_cons]
    rw [go _ _ (by omega)]
    simp only [Bind.bind, Except.bind]
    apply ih
    · intro i h hi
      exact go i _ (by omega)
    · have eq : start + 1 + count = start + (count + 1) := by omega
      intro h
      have hh := List.mem_cons_of_mem start h
      simpa only [eq] using (stop (eq ▸ hh))


private theorem rangeRun {β ε : Type} {limit n : Nat} (len : limit = n+1) (st : Nat → β) (out : β)
    (f : (i : Nat) → i ∈ [:limit] → β → Except ε (ForInStep β))
    (go : ∀ i h, i<n → f i h (st i) = .ok (.yield (st (i+1))))
    (stop : ∀ h, f n h (st n) = .ok (.done out)) :
    forIn' [:limit] (st 0) f = .ok out := by
  subst limit
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  apply runIndices 0 n st out
  · simpa using fun i h hi => go i _ hi
  · simpa using fun h => stop _

theorem trailing (input : ByteArray) (e : ElfFile) (sec : Section) (rs : Array DynEntry) (n : Nat)
    (rows : e.dynamic = some rs) (hsection : e.dynamicIdx.bind (e.sections[·]?) = some sec)
    (len : rs.size = n+2)
    (kept : ∀ i, (hi : i < n) → ((rs[i]'(by omega)).tag ≠ .null) ∧
      (rs[i]'(by omega)).isRpathish = false)
    (path : (rs[n]'(by omega)).isRpathish = true)
    (term : (rs[n+1]'(by omega)).tag = .null) :
    compactDynamicRows input e (pure ·.isRpathish) =
      .ok (.bytes (Encoder.splice input (sec.offset.val+n*16) ⟨Array.replicate 16 0⟩)) := by
  simp only [compactDynamicRows, rows, hsection]
  let st := fun i : Nat => MProd.mk i (MProd.mk (min i n) input)
  have init : st 0 = ⟨0,0,input⟩ := by simp [st]
  rw [← init, rangeRun (n := n+1) (by omega) st ⟨n+1,n,input⟩]
  · simp [Bind.bind, Except.bind, Pure.pure, Except.pure]
  · intro i hi h
    by_cases lt : i<n
    · obtain ⟨tag, noPath⟩ := kept i lt
      simp [st, Nat.min_eq_left (by omega : i≤n), Nat.min_eq_left (by omega : i+1≤n),
        tag, noPath, Bind.bind, Except.bind, Pure.pure, Except.pure]
    · have eq : i=n := by omega
      subst i
      have tag : (rs[n]'(by omega)).tag ≠ .null := by
        intro hn
        simp [DynEntry.isRpathish,hn] at path
      simp [st, tag, path, Bind.bind, Except.bind, Pure.pure, Except.pure]
  · intro h
    simp [st, term, Pure.pure, Except.pure]

def zeroRow : ByteArray := ⟨Array.replicate 16 0⟩

private theorem reads_before (input : ByteArray) (off n i : Nat)
    (fits : off+n*16+16 ≤ input.size) (lt : i<n) :
    Decode.decodeDynEntry (Encoder.splice input (off+n*16) zeroRow) (off+i*16) =
      Decode.decodeDynEntry input (off+i*16) := by
  have sz : zeroRow.size = 16 := rfl
  unfold Decode.decodeDynEntry
  have word (k : Nat) (hk : k ≤ 8) :=
    Reader.readU64_splice_disjoint input (off+n*16) zeroRow (by omega)
      (off+i*16+k) (by omega) (Or.inl (by omega))
  rw [word 0 (by decide), word 8 (by decide)]

private theorem zero_at (input : ByteArray) (pos : Nat) (fits : pos+16≤input.size) :
    Decode.decodeDynEntry (Encoder.splice input pos zeroRow) pos = ⟨.null,0⟩ := by
  have sz : zeroRow.size = 16 := rfl
  unfold Decode.decodeDynEntry
  have word (k : Nat) (hk : k ≤ 8) :=
    Reader.readU64_splice_at_off_inside input pos zeroRow (by omega) (pos+k) (by omega) (by omega)
  rw [word 0 (by decide),word 8 (by decide)]
  simp only [Nat.add_zero,Nat.add_sub_cancel_left,Nat.sub_self]
  rfl

private theorem scan (dst : ByteArray) (off n cap : Nat) (rs : Array DynEntry)
    (room : n < cap) (enough : n ≤ rs.size)
    (wire : ∀ i, (h : i<n) → Decode.decodeDynEntry dst (off+i*16) = rs[i]'(by omega))
    (live : ∀ i, (h : i<n) → (rs[i]'(by omega)).tag ≠ .null)
    (term : Decode.decodeDynEntry dst (off+n*16) = ⟨.null,0⟩) :
    Decode.decodeDynamic dst off cap = (rs.extract 0 n).push ⟨.null,0⟩ := by
  have loop (k i : Nat) (hk : i+k=n) :
      Decode.decodeDynamicLoop dst off cap i (rs.extract 0 i) = (rs.extract 0 n).push ⟨.null,0⟩ := by
    induction k generalizing i with
    | zero =>
      have eq : i=n := by omega
      subst i
      rw [Decode.decodeDynamicLoop]
      simp only [show ¬ n ≥ cap by omega, dite_false, Layout.dynEntrySize, term]
    | succ k ih =>
      have hi : i<n := by omega
      rw [Decode.decodeDynamicLoop]
      simp only [show ¬ i ≥ cap by omega, dite_false, Layout.dynEntrySize, wire i hi]
      split
      · rename_i bad; exact False.elim (live i hi bad)
      · rw [← Array.extract_succ_right (by omega) (by omega)]
        exact ih (i+1) (by omega)
  have z : rs.extract 0 0 = #[] := by simp
  change Decode.decodeDynamicLoop dst off cap 0 #[] = _
  rw [← z]
  exact loop n 0 (by omega)

/-- Production DYNAMIC decoding at the bound table origin reads the complete retained
prefix and the zero terminator. The independent header-to-table binding is separate. -/
theorem decode_trailing (input : ByteArray) (off n cap : Nat) (rs : Array DynEntry)
    (fits : off+n*16+16 ≤ input.size) (room : n < cap) (enough : n ≤ rs.size)
    (source : ∀ i, (h : i<n) → Decode.decodeDynEntry input (off+i*16) = rs[i]'(by omega))
    (live : ∀ i, (h : i<n) → (rs[i]'(by omega)).tag ≠ .null) :
    Decode.decodeDynamic (Encoder.splice input (off+n*16) zeroRow) off cap =
      (rs.extract 0 n).push ⟨.null,0⟩ :=
  scan _ off n cap rs room enough
    (fun i hi => (reads_before input off n i fits hi).trans (source i hi))
    live (zero_at input _ fits)

/-- Source-side table binding and extent assumptions suffice for actual compaction,
actual table re-decoding, and the unchanged read of every byte outside the slot. -/
theorem compact_readback (input : ByteArray) (e : ElfFile) (sec : Section)
    (rs : Array DynEntry) (n cap : Nat)
    (rows : e.dynamic = some rs) (hsection : e.dynamicIdx.bind (e.sections[·]?) = some sec)
    (len : rs.size = n+2)
    (kept : ∀ i, (hi : i < n) → ((rs[i]'(by omega)).tag ≠ .null) ∧
      (rs[i]'(by omega)).isRpathish = false)
    (path : (rs[n]'(by omega)).isRpathish = true)
    (term : (rs[n+1]'(by omega)).tag = .null)
    (fits : sec.offset.val+n*16+16 ≤ input.size) (room : n < cap)
    (wire : ∀ i, (hi : i<n) →
      Decode.decodeDynEntry input (sec.offset.val+i*16) = rs[i]'(by omega)) :
    ∃ out, compactDynamicRows input e (pure ·.isRpathish) = .ok (.bytes out) ∧
      out.size = input.size ∧
      Decode.decodeDynamic out sec.offset.val cap = (rs.extract 0 n).push ⟨.null,0⟩ ∧
      ∀ r, r < input.size →
        (r < sec.offset.val+n*16 ∨ sec.offset.val+n*16+16 ≤ r) →
        Reader.readU8 out r = Reader.readU8 input r := by
  refine ⟨Encoder.splice input (sec.offset.val+n*16) zeroRow, ?_, by simp, ?_, ?_⟩
  · exact trailing input e sec rs n rows hsection len kept path term
  · exact decode_trailing input _ n cap rs fits room (by omega) wire (fun i hi => (kept i hi).1)
  · intro r hr external
    apply Reader.readU8_splice_disjoint input _ zeroRow fits r hr
    change r+1 ≤ _ ∨ _+16 ≤ r
    omega

#print axioms runIndices
#print axioms rangeRun
#print axioms trailing
#print axioms zeroRow
#print axioms reads_before
#print axioms zero_at
#print axioms scan
#print axioms decode_trailing
#print axioms compact_readback

end Patchelf.Research.ProductionRemoval
