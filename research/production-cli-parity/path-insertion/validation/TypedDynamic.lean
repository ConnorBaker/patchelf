import Patchelf.Elf.ElfFile
import Patchelf.Elf.Schemas
namespace Patchelf.Research.TypedDynamic
open Elf
variable {pre : Array DynEntry} {address size index : UInt64} {pathTag : DynTag} {stop : DynEntry}
variable {oldSize newSize : Nat}

/-- The source-selected string-table descriptor changes; other row meanings stay. -/
def rewrite (address size : UInt64) (e : DynEntry) : DynEntry :=
  if e.tag = .strtab then { e with value := address }
  else if e.tag = .strsz then { e with value := size }
  else e

@[simp] theorem rewrite_tag (address size : UInt64) (e : DynEntry) :
    (rewrite address size e).tag = e.tag := by
  simp only [rewrite]; split <;> simp_all; split <;> simp_all

def insert (pre : Array DynEntry) (address size : UInt64)
    (pathTag : DynTag) (index : UInt64) (stop : DynEntry) : Array DynEntry :=
  ((pre.map (rewrite address size)).push ⟨pathTag,index⟩).push stop

@[simp] theorem insert_size : (insert pre address size pathTag index stop).size = pre.size+2 := by
  simp [insert]

theorem back_null (stopped : stop.tag = .null) :
    (insert pre address size pathTag index stop).back?.any
      (fun e => decide (e.tag = .null)) = true := by
  simp [insert,stopped]

theorem terminated (nonNull : ∀ e ∈ pre, e.tag ≠ .null)
    (pathNonNull : pathTag ≠ .null) (stopped : stop.tag = .null) :
    ∃ h : 0 < (insert pre address size pathTag index stop).size,
      ((insert pre address size pathTag index stop)[(insert pre address size pathTag index stop).size-1]'(by omega)).tag = .null ∧
      ∀ i hi, ((insert pre address size pathTag index stop)[i]'hi).tag = .null →
        i = (insert pre address size pathTag index stop).size-1 := by
  refine ⟨by simp,?_,?_⟩
  · simp only [insert,Array.size_push,Array.size_map,Array.getElem_push]
    simp only [show ¬ pre.size+2-1 < pre.size+1 by omega,dite_false]
    exact stopped
  · intro i hi null
    by_cases first : i < pre.size
    · have a : i < (pre.map (rewrite address size)).size := by simpa using first
      have b : i < ((pre.map (rewrite address size)).push ⟨pathTag,index⟩).size := by simp;omega
      simp only [insert,Array.getElem_push_lt b,Array.getElem_push_lt a,Array.getElem_map,rewrite_tag] at null
      exact False.elim (nonNull _ (Array.getElem_mem first) null)
    · by_cases next : i = pre.size
      · subst i
        have lt : pre.size < ((pre.map (rewrite address size)).push ⟨pathTag,index⟩).size := by simp
        simp only [insert,Array.getElem_push_lt lt] at null
        simp only [Array.getElem_push,Array.size_map,Nat.lt_irrefl,dite_false] at null
        exact False.elim (pathNonNull null)
      · simp only [insert_size] at hi ⊢
        omega

theorem rewrite_stringRef (read : (rewrite address size e).isStringRef = true) :
    rewrite address size e = e := by
  have tags : (rewrite address size e).tag = .needed ∨ (rewrite address size e).tag = .soname ∨ (rewrite address size e).tag = .rpath ∨ (rewrite address size e).tag = .runpath := by simpa [DynEntry.isStringRef,or_assoc] using read
  simp only [rewrite_tag] at tags
  have noTable : e.tag ≠ .strtab := by rcases tags with h|h|h|h <;> simp_all
  have noSize : e.tag ≠ .strsz := by rcases tags with h|h|h|h <;> simp_all
  simp [rewrite,noTable,noSize]

theorem stringRefs (old : ∀ e ∈ pre, e.isStringRef = true → e.value.toNat < oldSize)
    (grows : oldSize ≤ newSize) (pathFits : index.toNat < newSize)
    (stopped : stop.tag = .null) :
    ∀ (i : Nat) (hi : i < (insert pre address size pathTag index stop).size), ((insert pre address size pathTag index stop)[i]'hi).isStringRef = true →
      ((insert pre address size pathTag index stop)[i]'hi).value.toNat < newSize := by
  intro i hi ref
  generalize cellEq : (insert pre address size pathTag index stop)[i] = cell at ref ⊢
  have member : cell ∈ insert pre address size pathTag index stop := cellEq ▸ Array.getElem_mem hi
  clear cellEq
  simp only [insert,Array.mem_push,Array.mem_map] at member
  rcases member with (⟨e,he,eq⟩|eq)|eq
  · subst cell
    have same := rewrite_stringRef ref
    rw [same] at ref ⊢
    exact Nat.lt_of_lt_of_le (old e he ref) grows
  · subst cell
    exact pathFits
  · subst cell
    simp [DynEntry.isStringRef,stopped] at ref

/-- Actual stop-aware decoder, from its individual emitted wire rows. Capacity
may exceed the live rows; it is never confused with the new semantic count. -/
theorem decode_prefix (bs : ByteArray) (base cap : Nat) (pre : List DynEntry)
    (stop : DynEntry) (stopped : stop.tag = .null)
    (nonNull : ∀ e ∈ pre, e.tag ≠ .null) :
    ∀ (i : Nat) (acc : Array DynEntry), i+pre.length+1 ≤ cap →
      (∀ j (hj : j < pre.length+1), Decode.decodeDynEntry bs (base+(i+j)*Layout.dynEntrySize) =
        (pre++[stop])[j]'(by simpa using hj)) →
      Decode.decodeDynamicLoop bs base cap i acc = acc ++ (pre++[stop]).toArray := by
  induction pre with
  | nil =>
    intro i acc room observed
    have first := observed 0 (by simp)
    simp only [List.nil_append,List.getElem_cons_zero,Nat.add_zero] at first
    rw [Decode.decodeDynamicLoop,dif_neg (by omega),first]
    simp [stopped]
  | cons e rest ih =>
    intro i acc room observed
    have first := observed 0 (by simp)
    simp only [List.cons_append,List.getElem_cons_zero,Nat.add_zero] at first
    have live := nonNull e (by simp)
    have tailReads : ∀ j (hj : j < rest.length+1),
        Decode.decodeDynEntry bs (base+(i+1+j)*Layout.dynEntrySize) =
          (rest++[stop])[j]'(by simpa using hj) := by
      intro j hj
      have h := observed (j+1) (by simp only [List.length_cons];omega)
      simp only [List.cons_append,List.getElem_cons_succ] at h
      rw [show i+1+j = i+(j+1) by omega]
      exact h
    have remainderResult := ih (fun x hx => nonNull x (by simp [hx])) (i+1) (acc.push e) (by simp only [List.length_cons] at room;omega) tailReads
    rw [Decode.decodeDynamicLoop,dif_neg (by simp only [List.length_cons] at room;omega),first]
    cases ht : e.tag with
    | null => exact False.elim (live ht)
    | _ => simp only [ht]; simpa only [List.cons_append,List.push_append_toArray] using remainderResult

/-- Decoder endpoint used after source-derived slot readback. -/
theorem decode_rows (bs : ByteArray) (base cap : Nat) (pre : List DynEntry)
    (stop : DynEntry) (stopped : stop.tag = .null)
    (nonNull : ∀ e ∈ pre, e.tag ≠ .null) (room : pre.length+1 ≤ cap)
    (observed : ∀ j (hj : j < pre.length+1), Decode.decodeDynEntry bs (base+j*Layout.dynEntrySize) =
      (pre++[stop])[j]'(by simpa using hj)) :
    Decode.decodeDynamic bs base cap = (pre++[stop]).toArray := by
  simpa only [Decode.decodeDynamic,Nat.zero_add,Array.empty_append] using
    decode_prefix bs base cap pre stop stopped nonNull 0 #[] (by omega) (by simpa only [Nat.zero_add] using observed)

/-- The actual typed row decoder consumes exactly these two ordinary words. -/
theorem row_words (bs : ByteArray) (off : Nat) (e : DynEntry)
    (tag : Reader.readU64 bs off = e.tag.encodeU64)
    (value : Reader.readU64 bs (off+8) = e.value) : Decode.decodeDynEntry bs off = e := by
  cases e
  simp only [Decode.decodeDynEntry,Nat.add_zero,tag,value,DynTag.decodeU64_encodeU64]

/-- Unchanged raw tag, changed value; noncanonical unrelated bytes are untouched. -/
theorem row_revalue (source target : ByteArray) (off : Nat) (value : UInt64)
    (tag : Reader.readU64 target off = Reader.readU64 source off)
    (field : Reader.readU64 target (off+8) = value) :
    Decode.decodeDynEntry target off = { Decode.decodeDynEntry source off with value := value } := by
  simp only [Decode.decodeDynEntry,Nat.add_zero,tag,field]

/-- Exact emitted array at the actual production decoder. Wire-row evidence
is discharged by the writer's scalar effect; no target parser result is assumed. -/
theorem decode_insert (bs : ByteArray) (base cap : Nat)
    (nonNull : ∀ e ∈ pre, e.tag ≠ .null) (pathNonNull : pathTag ≠ .null)
    (stopped : stop.tag = .null) (room : pre.size+2 ≤ cap)
    (observed : ∀ j (hj : j < (insert pre address size pathTag index stop).size),
      Decode.decodeDynEntry bs (base+j*Layout.dynEntrySize) =
        (insert pre address size pathTag index stop)[j]'hj) :
    Decode.decodeDynamic bs base cap = insert pre address size pathTag index stop := by
  let live := (pre.map (rewrite address size)).push ⟨pathTag,index⟩
  have liveNonNull : ∀ e ∈ live.toList, e.tag ≠ .null := by
    intro e member
    simp only [Array.mem_toList_iff,live,Array.mem_push,Array.mem_map] at member
    rcases member with ⟨old,member,eq⟩|eq
    · subst e
      simpa only [rewrite_tag] using nonNull old member
    · subst e
      exact pathNonNull
  have decoded := decode_rows bs base cap live.toList stop stopped liveNonNull
    (by simpa [live] using room) (fun j hj => by
      have bound : j < (insert pre address size pathTag index stop).size := by simpa [live] using hj
      simpa only [←Array.toList_push,live,insert,Array.getElem_toList] using observed j bound)
  simpa only [←Array.toList_push,Array.toArray_toList,live,insert] using decoded
end Patchelf.Research.TypedDynamic
