import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView OrderedAdd StoredNeeded

namespace CompiledDependencies

/-- Predict both stable compactions exclusively from the two original row arrays and their elected pools. -/
def remove (src : ByteArray) (libs : List ByteArray) : Except String
    {result : ByteArray // ∃ ws reads, Licensed src ws reads ∧ result=emit src ws ∧
      (∀ word ∈ ws, word.1.bytes result=word.2) ∧ (∀ s ∈ reads, s.bytes result=s.bytes src)} := do
  let primary ← planNeededRemoval src libs false
  let v := primary.source
  let some q := dependencyCursor src | throw "no retained source cursor"
  let some ls := v.i386Pages src | throw "missing pages"
  let rows ← v.activeRuntimeRows src q.pos q.len (some ls)
  let span ← v.runtimeOrigin (some ls) src q.pos ((rows.size+1)*v.format.dynamic.size)
  let (addr,bytes) ← v.mappedPool src ls rows
  let pool ← v.runtimeOrigin (some ls) src addr bytes.size
  let extra ← neededAssignments src v.format ⟨span,rows,pool⟩ libs false
  let ws := primary.words++extra
  let reads := v.compactionReads (← v.section src ".dynamic")
  if h : Licensed src ws reads then
    return ⟨emit src ws,ws,reads,h,rfl,fun _ member => emit_word h member,fun _ member => emit_read h member⟩
  else throw "original source byte ownership conflict"

end CompiledDependencies
