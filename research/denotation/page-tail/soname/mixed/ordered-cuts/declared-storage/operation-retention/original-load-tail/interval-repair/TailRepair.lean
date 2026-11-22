import TailFrame
open Patchelf Elf ClassView StoredNeeded LoadTail

namespace TailFrame

def originalSpans (src : ByteArray) := do return intervals (← view src) src

/-- One contiguous candidate write per source suffix with file-backed target start.
Validation covers each actual file/zero origin in both activations. -/
def windows (src b : ByteArray) (spans : List Span) : Except String Words := do
  let (_,old,_) ← world src .linuxMain 4096
  let (_,placed,_) ← world b .linuxMain 4096
  let rows ← spans.mapM fun s => do
    let some off ← initialOffset placed b.size s.pos | return none
    let data ← (List.range s.len).mapM fun j => point src old (s.pos+j)
    return some ((⟨off,s.len⟩ : Span), (⟨data.toArray⟩ : ByteArray))
  return rows.reduceOption.reverse

def Both (src out : ByteArray) := ∃ spans, originalSpans src = .ok spans ∧
  kept src out spans .linuxMain ∧ kept src out spans .glibcOpened

/-- The caller may offer several sparse windows. Source compatibility and the
program/header/section selector licenses are checked before any emission. -/
def realize (src b : ByteArray) (ws : Words) : Except String {out // Both src out} := do
  let ⟨spans,source⟩ ← marked (originalSpans src)
  let frame ← ModeVirtual.header b ws
  let ⟨main⟩ ← check src b ws spans .linuxMain frame
  let ⟨shared⟩ ← check src b ws spans .glibcOpened frame
  return ⟨emit b ws, spans,source,main,shared⟩

def repair (src b : ByteArray) : Except String {out // Both src out} := do
  realize src b (← windows src b (← originalSpans src))

end TailFrame
