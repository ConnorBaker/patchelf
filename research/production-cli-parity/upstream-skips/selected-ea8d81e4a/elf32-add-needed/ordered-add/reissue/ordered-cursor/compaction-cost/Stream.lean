import Patchelf.CLI.Maps
open Patchelf Elf CLI ClassView
namespace StreamingTrial
open Patchelf.Elf.ClassView.DynamicRows
def foldKeptM [Monad m] (rows : Array α) (stop : α → Bool) (keep : α → m Bool) (initial : β)
    (copy : β → α → Nat → Nat → m β) : m (β × Nat × Nat) := do
  let mut state := initial
  let mut next := 0
  let mut count := 0
  for h : i in [:rows.size] do
    let row := rows[i]
    if stop row then break
    count := i+1
    if ← keep row then
      state ← copy state row i next
      next := next+1
  return (state,next,count)
def assignments (src : ByteArray) (f : Format) (table : Table)
    (keepRow : Nat × Nat → Except String Bool := fun row => pure (retained row)) :
    Except String StoredNeeded.Words := do
  let (words,keep,_) ← foldKeptM table.rows (fun _ => false) keepRow [] fun words row i keep => do
    let origin := table.span.pos+i*f.dynamic.size
    let into := table.span.pos+keep*f.dynamic.size
    let mut bytes := (Span.mk origin f.dynamic.size).bytes src
    if keep != i && row.1 == 0x70000035 then
      bytes ← f.put bytes f.dynamic 0 .value ((row.2+(i-keep)*f.dynamic.size) % 256^f.word)
    return (⟨into,f.dynamic.size⟩,bytes)::words
  return (⟨table.span.pos+(keep+1)*f.dynamic.size,(table.rows.size-keep)*f.dynamic.size⟩,
    ByteArray.mk (Array.replicate ((table.rows.size-keep)*f.dynamic.size) 0))::
    (⟨table.span.pos+keep*f.dynamic.size,f.dynamic.size⟩,
    (Span.mk (table.span.pos+table.rows.size*f.dynamic.size) f.dynamic.size).bytes src)::words
def compactDynamicRows (input : ByteArray) (e : ElfFile) (drop : DynEntry → Except CliError Bool) :
    Except CliError RunResult := do
  let some rows := e.dynamic | throw (Run.badPrecondition "compact DYNAMIC" "missing table")
  let some sec := e.dynamicIdx.bind (e.sections[·]?)
    | throw (Run.badPrecondition "compact DYNAMIC" "missing section")
  let (out,keep,count) ← foldKeptM rows (·.tag == .null) (fun row => Bool.not <$> drop row) input fun out row i keep => do
    if keep == i then return out
    let pos := sec.offset.val + keep * 16
    let rowBytes := input.copySlice (sec.offset.val + i*16) out pos 16
    if row.tag.encode != 0x70000035 then return rowBytes
    let value := row.value + ((i - keep) * 16).toUInt64
    return Encoder.splice rowBytes (pos+8) (Writer.writeU64 value)
  if keep == count then return .silent
  let zeros : ByteArray := ⟨Array.replicate ((count - keep) * 16) 0⟩
  return .bytes (Encoder.splice out (sec.offset.val + keep * 16) zeros)
