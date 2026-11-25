import JointWords
import PrefixRead
open Editor Header Dynamic FileReading
open private format_head from Named

namespace PrefixRead
def proveWords (staged : ByteArray) (ws : Writes) (i : Nat) (old : List WordRow)
    (ho : prefixWords staged = .ok old) (force : Bool := false) :
    Option (PLift (prefixWords (emit staged ws) = .ok ([(if force then 15 else 29,i),(flags1,nodeflib)] ++ old))) := do
  let ⟨src,hs⟩ ← Wheel.acquire (prefixSite staged)
  let ⟨dst,hd⟩ ← Wheel.acquire (prefixSite (emit staged ws))
  let view := View.schedule staged ws
  let f := format staged
  let body := src.1.entry.file.bytes staged
  let rows : List WordRow := [(if force then 15 else 29,i),(flags1,nodeflib)]
  let ⟨bound⟩ ← verified (i < 256^f.width)
  let g := format (view.read 0 64)
  let ⟨wide,big⟩ ← verified (g.wide = f.wide ∧ g.big = f.big)
  let ⟨assignment⟩ ← verified (view.area dst.1.entry.file = prefixBytes f rows body)
  have fmt : format (emit staged ws) = f := by
    rw [format_head]
    have h : g = f := show Format.mk g.wide g.big = Format.mk f.wide f.big by rw [wide,big]
    simpa only [g,view,View.schedule_eq,View.source] using h
  have original : wordsIn f body = .ok old := by simpa only [prefixWords,hs,bind,Except.bind] using ho
  have wf : ∀ r ∈ rows, r.1 ≠ 0 ∧ r.1 < 256^f.width ∧ r.2 < 256^f.width := by
    have h := word_bound f
    intro r hr
    simp [rows] at hr
    rcases hr with rfl | rfl <;> cases force <;> simp [flags1,nodeflib] <;> omega
  have h := wordsIn_prefixBytes f rows wf original
  have same : dst.1.entry.file.bytes (emit staged ws) = prefixBytes f rows body := by
    simpa only [view,View.schedule_eq,View.area_source] using assignment
  return ⟨by simpa only [prefixWords,hd,bind,Except.bind,fmt,same] using h⟩
end PrefixRead
