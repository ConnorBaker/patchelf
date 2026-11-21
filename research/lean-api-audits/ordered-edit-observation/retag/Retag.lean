import Active
import RewriteRange
open Patchelf Patchelf.Elf Patchelf.CLI

namespace OrderedRetag

def atRow (src : ByteArray) (base i : Nat) := Decode.decodeDynEntry src (base+i*16)

/-- Change by ordinal, including when two original occurrences have equal tag and index. -/
def afterRow (src : ByteArray) (base chosen i : Nat) : DynEntry :=
  let r := atRow src base i
  if i = chosen then {r with tag := .rpath} else r

theorem row_read (src : ByteArray) (base chosen i : Nat)
    (word : base+chosen*16+8 ≤ src.size) (row : base+i*16+16 ≤ src.size) :
    atRow (Encoder.splice src (base+chosen*16) (Writer.writeU64 15)) base i =
      afterRow src base chosen i := by
  have sz : (Writer.writeU64 15).size = 8 := by simp
  have v := Reader.readU64_splice_disjoint src (base+chosen*16) (Writer.writeU64 15)
    (by omega) (base+i*16+8) (by omega) (by by_cases h : i < chosen <;> omega)
  unfold atRow afterRow
  by_cases h : i = chosen
  · subst i
    have t := Reader.readU64_splice_at_off_inside src (base+chosen*16) (Writer.writeU64 15)
      (by omega) (base+chosen*16) (by omega) (by omega)
    simp [Decode.decodeDynEntry,atRow,t,v,readU64_writeU64]
    rfl
  · have t := Reader.readU64_splice_disjoint src (base+chosen*16) (Writer.writeU64 15)
      (by omega) (base+i*16) (by omega) (by by_cases h' : i < chosen <;> omega)
    simp [h,Decode.decodeDynEntry,atRow,t,v]

/-- The actual first-NULL decoder reopens the complete active table at its elected extent. -/
theorem reopen (src : ByteArray) (base chosen n cap : Nat) (hi : chosen < n) (room : n < cap)
    (fit : base + n*16 + 16 ≤ src.size)
    (live : ∀ j, j < n → (atRow src base j).tag ≠ .null)
    (stop : (atRow src base n).tag = .null) :
    Decode.decodeDynamic (Encoder.splice src (base+chosen*16) (Writer.writeU64 15)) base cap =
      ((List.range n).map (afterRow src base chosen)).toArray.push (atRow src base n) := by
  let rs := (List.range n).map (afterRow src base chosen)
  have len : rs.length = n := by simp [rs]
  have result := read_active (Encoder.splice src (base+chosen*16) (Writer.writeU64 15))
    base cap 0 rs (atRow src base n) stop #[] (by omega)
    (fun k => by
      have bound := k.isLt
      simpa [rs] using row_read src base chosen k.val (by omega) (by omega))
    (fun r mem => by
      obtain ⟨j,memj,rfl⟩ := List.mem_map.mp mem
      have lj := List.mem_range.mp memj
      by_cases he : j = chosen <;> simp [afterRow,he,live j lj])
    (by simpa [len,afterRow,show n ≠ chosen by omega] using
      row_read src base chosen n (by omega) (by omega))
  simpa [Decode.decodeDynamic,rs] using result

/-- Source permission for the exclusive-window branch to copy an already stored spelling. -/
def Stored (src text : ByteArray) (tag lo : Nat) : Prop :=
  lo+text.size < src.size ∧ (tag+8 ≤ lo ∨ lo+text.size < tag) ∧
  (∀ k, k < text.size → src[lo+k]? = text[k]?) ∧ src[lo+text.size]? = some 0

private theorem stays (src text : ByteArray) (tag lo : Nat)
    (word : tag+8 ≤ src.size) (old : Stored src text tag lo) :
    let out := Encoder.splice src tag (Writer.writeU64 15)
    rewritePathRange out lo (lo+text.size) text = out := by
  rcases old with ⟨bound,apart,bytes,zero⟩
  let out := Encoder.splice src tag (Writer.writeU64 15)
  have same (j : Nat) (h₁ : lo ≤ j) (h₂ : j ≤ lo+text.size) : out[j]? = src[j]? := by
    have w : (Writer.writeU64 15).size = 8 := by simp
    have a := Reader.readU8_splice_disjoint src tag (Writer.writeU64 15)
      (by omega) j (by omega) (by omega)
    have h : j < out.size := by simp [out]; omega
    simpa [Reader.readU8, getElem?_pos, h, show j < src.size by omega, out] using congrArg some a
  apply ByteArray.ext
  apply Array.ext_getElem?
  intro j
  change (rewritePathRange out lo (lo+text.size) text)[j]? = out[j]?
  rw [Research.VerdefPath.rewrite_byte _ _ _ _ _ (by omega) (by simpa [out] using bound) (by omega)]
  split
  · rename_i hj
    rw [same j (by omega) (by omega), ← hj, zero]
  · split
    · rename_i hj
      have b := bytes (j-lo) (by omega)
      rw [show lo+(j-lo) = j by omega] at b
      rw [same j (by omega) (by omega),b]
    · rfl

/-- Same counted spelling, existing ordinal, no growth or cache preemption. -/
theorem forced (opts : Options) (st : FlagFileState) (text : ByteArray)
    (rows : Array DynEntry) (pool : StringTable) (dyn strings : Section)
    (i : Nat) (other : Option Nat) (row : DynEntry)
    (force : opts.forceRpath = true) (notes : st.notes = none)
    (ready : requirePathPool st.bytes st.parsed.elf = .ok ())
    (defs : st.parsed.elf.sections.any (·.type == Layout.ShType.SHT_GNU_VERDEF) = false)
    (table : st.parsed.elf.dynamic = some rows) (many : (rows.filter (·.isRpathish)).size > 1)
    (names : st.parsed.elf.dynstr = some pool)
    (selected : ShrinkPath.occurrences rows.zipIdx (fun r => r.1.tag.encodeU64.toNat) Prod.snd false =
      (some i,other))
    (cell : rows[i]? = some row) (tag : row.tag = .runpath)
    (old : pool.lookup row.value.toNat = some text)
    (ds : st.parsed.elf.dynamicIdx.bind (st.parsed.elf.sections[·]?) = some dyn)
    (ss : st.parsed.elf.dynstrIdx.bind (st.parsed.elf.sections[·]?) = some strings)
    (n cap : Nat) (hi : i < n) (room : n < cap)
    (fit : dyn.offset.val+n*16+16 ≤ st.bytes.size)
    (live : ∀ j, j < n → (atRow st.bytes dyn.offset.val j).tag ≠ .null)
    (stop : (atRow st.bytes dyn.offset.val n).tag = .null)
    (short : st.parsed.elf.verneedIdx = none ∨
      ∀ v, Adapter.ofElfFile st.parsed.elf = .ok v →
          exclusiveSlotAt? st.bytes st.parsed.elf v row none (some text) = none ∨
          ∃ lo, exclusiveSlotAt? st.bytes st.parsed.elf v row none (some text) =
            some ((lo,lo+text.size),none) ∧
            Stored st.bytes text (dyn.offset.val+i*16) (strings.offset.val+lo)) :
    let predicted := ((List.range n).map (afterRow st.bytes dyn.offset.val i)).toArray.push
      (atRow st.bytes dyn.offset.val n)
    ∃ out, flagPathResult opts st text = .ok (.bytes out) ∧ out = Encoder.splice st.bytes (dyn.offset.val+i*16) (Writer.writeU64 15) ∧ out.size = st.bytes.size ∧
      Decode.decodeDynamic out dyn.offset.val cap = predicted ∧
      ShrinkPath.occurrences (Decode.decodeDynamic out dyn.offset.val cap) (·.tag.encodeU64.toNat) (·.value) =
        ShrinkPath.occurrences predicted (·.tag.encodeU64.toNat) (·.value) := by
  let out := Encoder.splice st.bytes (dyn.offset.val+i*16) (Writer.writeU64 15)
  have fresh := reopen st.bytes dyn.offset.val i n cap hi room fit live stop
  refine ⟨out, ?_, rfl, Encoder.splice_size .., fresh, congrArg (fun rs : Array DynEntry => ShrinkPath.occurrences rs (·.tag.encodeU64.toNat) (·.value)) fresh⟩
  dsimp only [out]
  simp only [flagPathResult, notes, table, Option.getD_some, decide_eq_true many,
    Bool.true_or, if_true]
  unfold replaceMultiplePathsBytes
  simp [withVersionPath, ready, defs, table, names, selected, cell, old, ds, ss, force, tag,
    bind, pure, Except.bind, Except.pure, Layout.dynEntrySize]
  rcases short with early | later
  · rw [if_pos early]; rfl
  · cases h : Adapter.ofElfFile st.parsed.elf with
    | error err => split <;> rfl
    | ok v =>
      rcases later v h with no | ⟨lo,slot,stored⟩
      · simp [Except.isOk,Except.mapError,no]; rfl
      · have keep := stays st.bytes text (dyn.offset.val+i*16) (strings.offset.val+lo)
          (by omega) stored
        have endAt : strings.offset.val+(lo+text.size) = strings.offset.val+lo+text.size := by omega
        simp [Except.isOk,Except.mapError,slot,endAt,show DynTag.rpath.encodeU64 = 15 by rfl,keep]

end OrderedRetag
