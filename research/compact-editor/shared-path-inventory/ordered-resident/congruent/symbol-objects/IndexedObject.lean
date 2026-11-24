import Subscriptions
import Editor.SymbolRename
open Editor Header Subscriptions

namespace Subscriptions
/-- A bounded independent ELF lookup for a single unambiguous, default-visible,
    unversion-hidden global object with its complete symbol-table hash membership. -/
def byName (b name : ByteArray) : Except String Value := do
  let r ← SymbolRename.read b
  let [i] := (List.range r.names.size).filter (fun i => r.names[i]? == some name)
    | throw "missing or ambiguous indexed name"
  let member := fun ix => match ix with
    | SymbolHash.Index.gnu first => first.any (· ≤ i)
    | .sysv ranks => (ranks[i]?.join).isSome
  unless !r.indices.isEmpty && r.indices.all member do throw "unindexed object"
  let some body := r.descriptors[i]? | throw "missing descriptor"
  let f := format b
  unless (← f.read body (f.pick 8 0) 1) == 17 && (← f.read body (f.pick 9 1) 1)%4 == 0 do
    throw "unsupported binding or visibility"
  if let some table := r.versions then
    let id ← f.read table (2*i) 2
    unless 0 < id && id < 32768 do throw "hidden version"
  let size ← f.read body (f.pick 4 12) f.width
  let (_,(_,ss)) ← readDirectory b
  let some ti := ss.findIdx? (·.kind == 11) | throw "missing dynamic symbols"
  observe b ⟨ti,11,i,name,0,size⟩
end Subscriptions
