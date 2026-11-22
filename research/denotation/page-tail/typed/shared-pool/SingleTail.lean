import Patchelf.Elf.EvacuatedPool
open Patchelf.Elf ClassView MappedPathSet TailPlacement
namespace SingleTail

private def triple (src : ByteArray) : Except String (PathNameSource × Nat) := do
  let some s ← pathNameSource src | throw "missing original path roles"
  let p ← (parse src).mapError reprStr
  return (s,(FileTrailer.split src p.elf).body.size)


/-- Move the opaque trailer once, retaining only separately enrolled original
absolute windows inside its old extent. The ELF source itself supplies object
windows for every elected activation. -/
def realize (src raw : ByteArray) (absolute : List Span) : Except String ByteArray := do
  let (s,body) ← triple src
  let some first := s.linked[0]? | throw "missing source pool"
  let tail : Span := ⟨body,src.size-body⟩
  let kept := absolute ++ (← objectProtectionAt src s (.ok [tail]))
  need (absolute.all (·.within src.size)) "absolute resource outside source file"
  let payload := first.pool ++ raw.push 0
  let starts := (body :: kept.map (fun r => r.pos+r.len)).filter (body ≤ ·)
  let compatible := fun (pos : Nat) =>
    let area := Span.mk pos payload.size
    area.within src.size && kept.all (fun r => !(r.overlaps area) || Id.run do
      let lo := max pos r.pos
      let hi := min (pos+payload.size) (r.pos+r.len)
      return src.extract lo hi == payload.extract (lo-pos) (hi-pos))
  let some pos := (starts.filter compatible).min? | throw "no registered pool window"
  let relocated ← evacuate src s.view body
  let mut blank := (ByteArray.mk (Array.replicate tail.len 0)).copySlice 0 relocated body tail.len
  for r in kept do
    let lo := max body r.pos
    let n := min src.size (r.pos+r.len)-lo
    blank := src.copySlice lo blank lo n
  let some mid ← pathNameSource blank | throw "no relocated roles"
  let out ← moveRawPoolUsing blank mid raw true (some ⟨pos,src.size-pos⟩)
  let clean ← cleanup src s out (moved:=true)
  let result ← check src s raw true clean
  let (_,stop) ← triple result
  need (result.extract stop result.size == tail.bytes src && kept.all (fun r => r.bytes result == r.bytes src))
    "trailer or enrolled absolute resource changed"
  return result
end SingleTail
