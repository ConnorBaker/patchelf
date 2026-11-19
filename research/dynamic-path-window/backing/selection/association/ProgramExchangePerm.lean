import NoteSwapRemoval
import Mathlib.Data.List.Forall2
import Batteries.Data.List.Perm

namespace ElfDenotation.NoteSwapRemoval
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore

private theorem origin_row (base i j k : Nat) (byte : Fin 56) :
    origin (base+56*i) (base+56*j) (base+56*k+byte.val) =
      base+56*(if k=i then j else if k=j then i else k)+byte.val := by
  have small := byte.isLt
  by_cases left : k=i
  · subst k
    have hit : base+56*i ≤ base+56*i+byte.val ∧ base+56*i+byte.val < base+56*i+56 := by omega
    simp [origin,hit]
  · have miss : ¬(base+56*i ≤ base+56*k+byte.val ∧ base+56*k+byte.val < base+56*i+56) := by omega
    by_cases right : k=j
    · subst k
      have hit : base+56*j ≤ base+56*j+byte.val ∧ base+56*j+byte.val < base+56*j+56 := by omega
      simp [origin,miss,hit,left]
    · have miss' : ¬(base+56*j ≤ base+56*k+byte.val ∧ base+56*k+byte.val < base+56*j+56) := by omega
      simp [origin,miss,miss',left,right]

private theorem readProgram_raw (format : Format) (source : Buffer) (base : Nat)
    (fits : (⟨base⟩ : Span (rowSize (program format.cls))).Fits source) :
    ((readProgram format base).run source).value = .ok (programInterpret format
      ((⟨base⟩ : Span (rowSize (program format.cls))).field source fits |>.getBytes source.bytes)) := by
  simp only [readProgram,Schema.readRow,GrowRead.value_bind]
  rw [GrowRead.readSpan_field _ source fits]
  rfl

/-- Exchange complete actual rows, including arbitrary noncanonical field bytes. -/
theorem readProgram_exchange (source : Buffer) (order : ByteOrder) (base i j k count : Nat)
    (hi : i<count) (hj : j<count) (hk : k<count) (fits : base+56*count ≤ source.size) :
    ((readProgram ⟨.elf64,order⟩ (base+56*k)).run
      (exchange source (base+56*i) (base+56*j))).value =
      ((readProgram ⟨.elf64,order⟩ (base+56*(if k=i then j else if k=j then i else k))).run source).value := by
  let destination := if k=i then j else if k=j then i else k
  have destBound : destination<count := by
    dsimp only [destination]
    split
    · exact hj
    · split
      · exact hi
      · exact hk
  have sourceFit : (⟨base+56*destination⟩ : Span (rowSize (program .elf64))).Fits source := by
    change base+56*destination+56 ≤ source.size
    omega
  have targetFit : (⟨base+56*k⟩ : Span (rowSize (program .elf64))).Fits
      (exchange source (base+56*i) (base+56*j)) := by
    change base+56*k+56 ≤ source.size
    omega
  rw [readProgram_raw _ _ _ targetFit,readProgram_raw _ _ _ sourceFit]
  apply congrArg (fun bytes => Except.ok (programInterpret ⟨.elf64,order⟩ bytes))
  funext byte
  have small : byte.val<56 := byte.isLt
  have destByte : base+56*destination+byte.val<source.size := by omega
  change (exchange source (base+56*i) (base+56*j)).bytes ⟨base+56*k+byte.val,_⟩ =
    source.bytes ⟨base+56*destination+byte.val,_⟩
  change source.byte (origin (base+56*i) (base+56*j) (base+56*k+byte.val)) = _
  have moved := origin_row base i j k ⟨byte.val,small⟩
  simp only [moved]
  change source.byte (base+56*destination+byte.val) = source.bytes ⟨_,destByte⟩
  simp only [Buffer.byte,destByte,↓reduceDIte]

/-- The SAME actual PHT reader decodes exactly a list swap; hence the result
is a permutation without per-field reconstruction or target-read premises. -/
theorem readPrograms_exchange_perm (source : Buffer) (order : ByteOrder) (h : HeaderValues .elf64)
    (rows : List Program) (i j : Nat) (sourceRead : readPrograms source order h = .ok rows)
    (hi : i<rows.length) (hj : j<rows.length)
    (fits : h.phoff.val+56*rows.length ≤ source.size) :
    readPrograms (exchange source (h.phoff.val+56*i) (h.phoff.val+56*j)) order h =
      .ok (rows.swap i j) ∧ (rows.swap i j).Perm rows := by
  refine ⟨?_,List.swap_perm rows i j⟩
  change (List.range h.phnum.val).mapM (fun k =>
    ((readProgram ⟨.elf64,order⟩ (h.phoff.val+k*56)).run source).value) = .ok rows at sourceRead
  have sourceRows := List.mapM_eq_ok_iff_forall₂.mp sourceRead
  have count : h.phnum.val=rows.length := by simpa using sourceRows.length_eq
  change (List.range h.phnum.val).mapM (fun k =>
    ((readProgram ⟨.elf64,order⟩ (h.phoff.val+k*56)).run _).value) = .ok (rows.swap i j)
  apply List.mapM_eq_ok_iff_forall₂.mpr
  apply List.forall₂_iff_get.mpr
  refine ⟨by simp [count],?_⟩
  intro k hk hl
  have bound : k<rows.length := by simpa only [List.length_range,count] using hk
  have rowRead (q : Nat) (hq : q<rows.length) :
      ((readProgram ⟨.elf64,order⟩ (h.phoff.val+56*q)).run source).value = .ok rows[q] := by
    have r := sourceRows.get (i := q) (by simpa [count] using hq) hq
    simpa only [List.get_eq_getElem,List.getElem_range,show rowSize (program .elf64)=56 from rfl,Nat.mul_comm] using r
  let d := if k=i then j else if k=j then i else k
  have db : d<rows.length := by
    dsimp only [d]
    split
    · exact hj
    · split
      · exact hi
      · exact bound
  have swapRow : rows[d] = (rows.swap i j)[k] := by
    by_cases left : k=i
    · subst k
      simpa only [d,ite_true] using (List.getElem_swap_left_of_lt hj hl).symm
    · by_cases right : k=j
      · subst k
        simpa only [d,left,ite_false,ite_true] using (List.getElem_swap_right_of_lt hi hl).symm
      · simpa only [d,left,right,ite_false] using (List.getElem_swap_of_ne left right hl).symm
  have moved := readProgram_exchange source order h.phoff.val i j k rows.length hi hj bound fits
  have result := moved.trans ((rowRead d db).trans (congrArg Except.ok swapRow))
  simpa only [List.get_eq_getElem,List.getElem_range,Nat.mul_comm] using result

end ElfDenotation.NoteSwapRemoval
