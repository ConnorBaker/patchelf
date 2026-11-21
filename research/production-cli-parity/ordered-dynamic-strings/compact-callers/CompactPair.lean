import Patchelf.CLI.Maps
import Init.Data.Range.Lemmas
namespace Patchelf.Research.CompactPair
open Elf CLI

def moved (input : ByteArray) (off : Nat) (row : DynEntry) : ByteArray :=
  let copied := input.copySlice (off+16) input off 16
  if row.tag.encode == 0x70000035 then
    Encoder.splice copied (off+8) (Writer.writeU64 (row.value+16))
  else copied

def output (input : ByteArray) (off : Nat) (row : DynEntry) : ByteArray :=
  Encoder.splice (moved input off row) (off+16) ⟨Array.replicate 16 0⟩

theorem compact_three (input : ByteArray) (e : ElfFile) (sec : Section)
    (a b : DynEntry) (drop : DynEntry → Except CliError Bool)
    (rows : e.dynamic = some #[a,b,⟨.null,0⟩])
    (hsection : e.dynamicIdx.bind (e.sections[·]?) = some sec)
    (aliveA : a.tag ≠ .null) (aliveB : b.tag ≠ .null)
    (remove : drop a = .ok true) (retain : drop b = .ok false) :
    compactDynamicRows input e drop = .ok (.bytes (output input sec.offset.val b)) := by
  by_cases relative : b.tag.encode = 0x70000035 <;>
    simp [relative,compactDynamicRows,rows,hsection,Std.Legacy.Range.forIn'_eq_forIn'_range',
    Std.Legacy.Range.size,List.range',List.forIn'_cons,aliveA,aliveB,remove,retain,
    moved,output,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem path_three (input : ByteArray) (e : ElfFile) (sec : Section)
    (a b : DynEntry) (rows : e.dynamic = some #[a,b,⟨.null,0⟩])
    (hsection : e.dynamicIdx.bind (e.sections[·]?) = some sec)
    (aliveA : a.tag ≠ .null) (aliveB : b.tag ≠ .null)
    (remove : a.isRpathish = true) (retain : b.isRpathish = false) :
    compactDynamicRows input e (pure ·.isRpathish) =
      .ok (.bytes (output input sec.offset.val b)) :=
  compact_three input e sec a b _ rows hsection aliveA aliveB
    (by simp [remove, Pure.pure, Except.pure]) (by simp [retain, Pure.pure, Except.pure])

theorem needed_three (input : ByteArray) (e : ElfFile) (sec : Section)
    (a b : DynEntry) (libs : List ByteArray) (ds : StringTable) (name : ByteArray)
    (rows : e.dynamic = some #[a,b,⟨.null,0⟩])
    (hsection : e.dynamicIdx.bind (e.sections[·]?) = some sec)
    (pool : e.dynstr = some ds) (nonempty : libs.isEmpty = false)
    (tagA : a.tag = .needed) (aliveB : b.tag ≠ .null) (tagB : b.tag ≠ .needed)
    (lookup : ds.lookup a.value.toNat = some name)
    (selected : (Std.HashSet.ofList libs).contains name = true) :
    removeNeededManyBytes input e libs = .ok (.bytes (output input sec.offset.val b)) := by
  simp only [removeNeededManyBytes, nonempty, Bool.false_eq_true, ↓reduceIte, pool, pure_bind]
  apply compact_three input e sec a b _ rows hsection (by simp [tagA]) aliveB
  · simp [tagA, lookup, selected, Pure.pure, Except.pure]
  · simp [tagB, Pure.pure, Except.pure]

theorem first_error (input : ByteArray) (e : ElfFile) (sec : Section)
    (a b : DynEntry) (drop : DynEntry → Except CliError Bool) (err : CliError)
    (rows : e.dynamic = some #[a,b,⟨.null,0⟩])
    (hsection : e.dynamicIdx.bind (e.sections[·]?) = some sec)
    (aliveA : a.tag ≠ .null) (failure : drop a = .error err) :
    compactDynamicRows input e drop = .error err := by
  simp [compactDynamicRows, rows, hsection, Std.Legacy.Range.forIn'_eq_forIn'_range',
    Std.Legacy.Range.size, List.range', List.forIn'_cons, aliveA, failure,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem second_error (input : ByteArray) (e : ElfFile) (sec : Section)
    (a b : DynEntry) (drop : DynEntry → Except CliError Bool) (err : CliError)
    (rows : e.dynamic = some #[a,b,⟨.null,0⟩])
    (hsection : e.dynamicIdx.bind (e.sections[·]?) = some sec)
    (aliveA : a.tag ≠ .null) (aliveB : b.tag ≠ .null)
    (remove : drop a = .ok true) (failure : drop b = .error err) :
    compactDynamicRows input e drop = .error err := by
  simp [compactDynamicRows, rows, hsection, Std.Legacy.Range.forIn'_eq_forIn'_range',
    Std.Legacy.Range.size, List.range', List.forIn'_cons, aliveA, aliveB, remove, failure,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem needed_invalid_first (input : ByteArray) (e : ElfFile) (sec : Section)
    (a b : DynEntry) (libs : List ByteArray) (ds : StringTable)
    (rows : e.dynamic = some #[a,b,⟨.null,0⟩])
    (hsection : e.dynamicIdx.bind (e.sections[·]?) = some sec)
    (pool : e.dynstr = some ds) (nonempty : libs.isEmpty = false)
    (tagA : a.tag = .needed) (lookup : ds.lookup a.value.toNat = none) :
    removeNeededManyBytes input e libs =
      .error (Run.badPrecondition "remove-needed" "invalid NEEDED name") := by
  simp only [removeNeededManyBytes, nonempty, Bool.false_eq_true, ↓reduceIte, pool, pure_bind]
  apply first_error input e sec a b _ _ rows hsection (by simp [tagA])
  simp only [tagA, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, lookup]
  rfl

theorem stops_before_callback (input : ByteArray) (e : ElfFile) (sec : Section)
    (b : DynEntry) (drop : DynEntry → Except CliError Bool)
    (rows : e.dynamic = some #[⟨.null,0⟩,b,⟨.null,0⟩])
    (hsection : e.dynamicIdx.bind (e.sections[·]?) = some sec) :
    compactDynamicRows input e drop = .ok .silent := by
  simp [compactDynamicRows, rows, hsection, Std.Legacy.Range.forIn'_eq_forIn'_range',
    Std.Legacy.Range.size, List.range', List.forIn'_cons,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

end Patchelf.Research.CompactPair
