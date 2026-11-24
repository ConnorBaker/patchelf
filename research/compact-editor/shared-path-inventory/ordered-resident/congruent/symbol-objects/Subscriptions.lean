import Editor.Dynamic
import Batteries.Tactic.OpenPrivate
open Editor Header Acquisition
open private objectWindows mapped effectiveRead sourcePages require from Editor.Dynamic

namespace Subscriptions

/-- A table and symbol ordinal with their original kind and spelling. The required
    subrange is relative to that symbol, independently of the table that enrolled it. -/
structure Key where
  table : Nat
  kind : Nat
  ordinal : Nat
  name : ByteArray
  skip : Nat
  length : Nat

abbrev Tables := Section.Table × Section.Table
structure Site where
  extent : Area
  name : Area
  value : Area
abbrev Value := Area × ByteArray

private def symbol (f : Format) (ss : Array Entry) (table ordinal : Nat) :
    Reading (Entry × Nat × Nat × Nat) := do
  let some t := ss[table]? | throw "missing subscribed symbol table"
  let stride := f.pick 16 24
  unless (t.kind == 2 || t.kind == 11) && ordinal < t.file.len/stride && t.file.len%stride == 0 &&
      (← field f (t.base + f.pick 36 56) f.width) == stride do throw "invalid subscribed symbol ordinal"
  let p := t.file.pos + stride*ordinal
  let owner ← field f (p + f.pick 14 6) 2
  unless (← field f (p + f.pick 12 4) 1)%16 == 1 && 0 < owner && owner < min ss.size 0xff00 do
    throw "missing defined object"
  return (t,← field f p 4,← field f (p + f.pick 4 8) f.width,← field f (p + f.pick 8 16) f.width)

def enroll (b : ByteArray) (ss : Array Entry) (memory : Area) (dynamicRoot : Option Entry) :
    Except String (List Key) := do
  (← objectWindows ss b memory dynamicRoot).mapM fun (base,ordinal,part) => do
    let some table := ss.findIdx? (·.base == base) | throw "missing original symbol table"
    let (t,idx,va,_) ← (symbol (format b) ss table ordinal).run.run b
    let some strings := ss[t.info]? | throw "missing original names"
    let name ← StringPool.lookup (strings.file.bytes b) idx
    return ⟨table,t.kind,ordinal,name,memory.pos+part.pos-va,part.len⟩

/-- Resolve each original object independently through its own st_value, st_size
    and the final readable page mappings. A retired table plays no role here. -/
def site (tabs : Tables) (k : Key) : Reading Site := do
  let f := format (← fetch ⟨0,6⟩)
  let ss := tabs.2.2
  let ps := tabs.1.2
  let (t,i,va,len) ← symbol f ss k.table k.ordinal
  let some str := ss[t.info]? | throw "missing subscribed names"
  unless t.kind == k.kind && str.kind == 3 && i+k.name.size+1 ≤ str.file.len do throw "changed subscribed symbol"
  unless k.length > 0 && k.skip+k.length ≤ len do throw "shortened subscribed object"
  let address := va+k.skip
  let (_,off) ← liftExcept (mapped ps ⟨address,k.length⟩)
  unless effectiveRead ps (sourcePages ps none) off address k.length do throw "unreadable subscribed mapping"
  return ⟨⟨va,len⟩,⟨str.file.pos+i,k.name.size+1⟩,⟨off,k.length⟩⟩

def observe (b : ByteArray) (k : Key) : Except String Value := do
  let s ← (site (← readDirectory b) k).run.run b
  unless s.name.bytes b == k.name.push 0 do throw "changed subscribed symbol name"
  return (s.extent,s.value.bytes b)
end Subscriptions
