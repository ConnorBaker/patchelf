import Patchelf.CLI.Maps
import Init.Data.Range.Lemmas
namespace Patchelf.CLI
open Patchelf.Elf
def original (input : ByteArray) (e : ElfFile) (drop : DynEntry → Except CliError Bool) :
    Except CliError RunResult := do
  let some rows := e.dynamic | throw (Run.badPrecondition "compact DYNAMIC" "missing table")
  let some sec := e.dynamicIdx.bind (e.sections[·]?)
    | throw (Run.badPrecondition "compact DYNAMIC" "missing section")
  let mut out := input
  let mut keep := 0
  let mut count := 0
  for h : i in [:rows.size] do
    let row := rows[i]
    if row.tag == .null then break
    count := i+1
    if ← drop row then continue
    if keep != i then
      let pos := sec.offset.val + keep * 16
      out := input.copySlice (sec.offset.val + i*16) out pos 16
      if row.tag.encode == 0x70000035 then
        let value := row.value + ((i - keep) * 16).toUInt64
        out := Encoder.splice out (pos+8) (Writer.writeU64 value)
    keep := keep + 1
  if keep == count then return .silent
  let zeros : ByteArray := ⟨Array.replicate ((count - keep) * 16) 0⟩
  return .bytes (Encoder.splice out (sec.offset.val + keep * 16) zeros)


private def oldFrom (input : ByteArray) (drop : DynEntry → Except CliError Bool)
    (rows : Array DynEntry) (off first kept : Nat) (previous : ByteArray) :
    Except CliError RunResult := do
  let mut out := previous
  let mut keep := kept
  let mut count := first
  for h : i in [first:rows.size] do
    let row := rows[i]
    if row.tag == .null then break
    count := i+1
    if ← drop row then continue
    if keep != i then
      let pos := off + keep * 16
      out := input.copySlice (off + i*16) out pos 16
      if row.tag.encode == 0x70000035 then
        let value := row.value + ((i - keep) * 16).toUInt64
        out := Encoder.splice out (pos+8) (Writer.writeU64 value)
    keep := keep + 1
  if keep == count then return .silent
  let zeros : ByteArray := ⟨Array.replicate ((count - keep) * 16) 0⟩
  return .bytes (Encoder.splice out (off + keep * 16) zeros)



private theorem walkEq (input : ByteArray) (drop : DynEntry → Except CliError Bool)
    (rows : Array DynEntry) (off i keep : Nat) (out : ByteArray) (le : i ≤ rows.size) :
    oldFrom input drop rows off i keep out = compactActive input drop rows off i keep out := by
  rw [compactActive]
  by_cases live : i < rows.size
  · have size : rows.size-i = (rows.size-(i+1))+1 := by omega
    have next (k : Nat) (b : ByteArray) := walkEq input drop rows off (i+1) k b (by omega)
    simp only [oldFrom,Std.Legacy.Range.forIn'_eq_forIn'_range',Std.Legacy.Range.size,
      Nat.add_sub_cancel,Nat.div_one,size,List.range'_succ,List.forIn'_cons] at next ⊢
    simp [Pure.pure,Except.pure,Bind.bind,Except.bind] at next
    by_cases term : rows[i].tag = .null
    · simp [live,term,Pure.pure,Except.pure,Bind.bind,Except.bind]
    · cases decision : drop rows[i] with
      | error e => simp [live,term,decision,Pure.pure,Except.pure,Bind.bind,Except.bind]
      | ok v =>
        cases v <;> by_cases same : keep = i <;> by_cases rel : rows[i].tag.encode = 0x70000035 <;>
          simp [live,term,decision,same,rel,Pure.pure,Except.pure,Bind.bind,Except.bind] <;> apply next
  · have eq : i=rows.size := by omega
    subst i
    simp [oldFrom,Std.Legacy.Range.forIn'_eq_forIn'_range',Std.Legacy.Range.size,
      Pure.pure,Except.pure,Bind.bind,Except.bind]
termination_by rows.size-i

theorem compatible (input : ByteArray) (e : ElfFile) (drop : DynEntry → Except CliError Bool) :
    original input e drop = compactDynamicRows input e drop := by
  cases rows : e.dynamic with
  | none => simp [original,compactDynamicRows,rows]
  | some rs =>
    cases sec : e.dynamicIdx.bind (e.sections[·]?) with
    | none => simp [original,compactDynamicRows,rows,sec]
    | some d =>
      simpa only [original,compactDynamicRows,rows,sec,oldFrom] using
        walkEq input drop rs d.offset.val 0 0 input (Nat.zero_le _)
#print axioms compatible
end Patchelf.CLI
