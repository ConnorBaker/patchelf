import ElfTheory.CachedReplacement
open ElfTheory Editor Editor.Header

def main (args : List String) : IO Unit := do
  let [first,other] := args.take 2 | throw <| IO.userError "expected both original readers, followed by realized files"
  let src ← IO.FS.readBinFile first
  let neighbor ← IO.FS.readBinFile other
  let some roles := CachedReplacement.roles src | throw <| IO.userError "missing version and name roles"
  let some aux := CachedReplacement.subscribers src | throw <| IO.userError "unavailable original pool subscribers"
  unless ResolutionNote.state src == ResolutionNote.state neighbor && Removal.observe src == Removal.observe neighbor &&
      CachedReplacement.roles neighbor == some roles && CachedReplacement.subscribers neighbor == some aux do
    throw <| IO.userError "original NOTE, row, pool or version readings differ"
  let erasure (b : ByteArray) := do
    let (ws,_) ← ResolutionNote.erasure (fun _ _ _ => .ok []) b
    let ((_,ps),(_,ss)) ← readDirectory b
    let spans ← CachedReplacement.storage b ps ss (ws.map fun (p,v) => ⟨p,v.size⟩)
    return (spans,spans.filter fun a => !preserves b [a] ws)
  let (licensed,[watch]) ← IO.ofExcept (erasure src) | throw <| IO.userError "expected exactly one raw-byte veto"
  unless watch.len == 1 && (← IO.ofExcept (erasure neighbor)).2.isEmpty do throw <| IO.userError "neighbor also vetoed"
  let isOwner := fun (r : NeededRead.Role × ByteArray) => r.1 == .owner || r.1 == .linkedOwner
  let owners := roles.filter isOwner
  unless owners == [(.owner,"libz.so.1".toUTF8),(.linkedOwner,"libz.so.1".toUTF8)] do throw <| IO.userError "wrong owners"
  for file in args.drop 2 do
    let out ← IO.FS.readBinFile file
    let some fresh := CachedReplacement.roles out | throw <| IO.userError "missing final roles"
    unless fresh.filter isOwner == owners && CachedReplacement.subscribers out == some aux &&
        licensed.all (fun a => a.bytes src == a.bytes out) do throw <| IO.userError "lost original subscriber"
  IO.println s!"Only erasing file byte {watch.pos} conflicts. All {licensed.length} original spans and {aux.1.length} auxiliary names survive both placements."
