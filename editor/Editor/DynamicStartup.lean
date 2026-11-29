import Editor.Header

namespace Editor.DynamicStartup

inductive Value where
  | raw
  | debugger (selected : Bool)
  | biased (operand : Nat)
  deriving BEq

/-- Last canonical tag determines glibc's adjusted operands. musl also publishes
    the debugger pointer in earlier DEBUG rows of its main executable. -/
def values (rows : List (Nat × Nat)) (adjust : Bool) (machine : Nat) (externalDebug := false) : Array Value := Id.run do
  let mut seen := []
  let mut values := #[]
  for (tag,operand) in rows.reverse do
    let ptr := match tag with
      | 3 | 4 | 5 | 6 | 36 | 23 | 0x6ffffff0 | 0x6ffffef5 => true
      | 7 => [18,20,22,62,183].contains machine
      | 0x70000000 => machine == 20 && rows.any (·.1 == 23)
      | 17 => [3,40].contains machine
      | _ => false
    let mut effect := Value.raw
    if (tag == 21 && !externalDebug) || (adjust && ptr) then
      let last := !seen.contains tag
      if last then seen := tag :: seen
      if tag == 21 then effect := .debugger last
      else if last && (!(tag == 7 || tag == 17) || operand != 0) then effect := .biased operand
    values := values.push effect
  return values.reverse

/-- Compare startup interpretations at the same operand addresses in a table
    whose origin is fixed. Both predicates take a byte offset from that origin.
    The caller supplies the enrolled readers and effective writable mappings. -/
def permission (old new : List (Nat × Nat)) (runtime : Option Header.Entry) (machine width : Nat)
    (privateSlot writable : Nat → Bool) (externalDebug := false) : Except String Unit := do
  let effects := fun rs => runtime.elim #[] fun p => values rs (p.info &&& 2 != 0 && ![8,243].contains machine) machine externalDebug
  let before := effects old
  let after := effects new
  for i in [:max before.size after.size] do
    let was := before[i]?.getD .raw
    let now := after[i]?.getD .raw
    if was != now then
      let off := i*(2*width)+width
      unless privateSlot off do throw "retained reader observes changed startup value"
      let needsWrite := match was, now with
        | _, .raw | .biased _, .biased _ | .debugger true, .debugger _ => false
        | _, _ => true
      if needsWrite && !writable off then throw "read-only startup slot"

end Editor.DynamicStartup
