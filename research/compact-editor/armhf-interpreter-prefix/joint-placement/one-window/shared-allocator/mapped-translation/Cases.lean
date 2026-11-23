import Bound
open Editor.Header

private def inspect (old new : ByteArray) : Except String String := do
  let ((o,ps),_) ← readDirectory old
  let ((n,rs),_) ← readDirectory new
  let some base := ps.find? (·.kind == 1) | throw "no LOAD"
  let δ := n.pos-o.pos
  let applicable := (prefixMapping ps rs δ base.va).isSome
  let some p := ps.find? (·.kind == 6) | return s!"files {old.size}/{new.size} rows {ps.size}/{rs.size}, translated={applicable}, no original PT_PHDR"
  let some r := rs.find? (·.kind == 6) | throw "lost PT_PHDR"
  let worlds := pageSizes.filter (compatible ps)
  let read := fun flags : Nat => flags &&& 4 != 0
  if applicable then
    unless r.file.pos == p.file.pos+δ && r.file.pos == n.pos && o.pos == p.file.pos && p.va == r.va &&
        r.file.len == p.file.len && p.file.len == o.len && r.file.len == n.len do throw "PT_PHDR not translated"
    for q in worlds do
      unless δ%q == 0 && filePagesWith ps q read o.pos p.va o.len &&
        filePagesWith rs q read n.pos r.va n.len do throw "PT_PHDR mapping"
  return s!"bytes {old.size}/{new.size}, rows {ps.size}/{rs.size}, {worlds}, translated={applicable}, PT_PHDR file {p.file.pos}/{r.file.pos}, VA {p.va}/{r.va}, active bytes equal={p.file.bytes old == r.file.bytes new}"

private def entry (o va file mem flags : Nat) : Entry := ⟨0,1,⟨o,file⟩,va,mem,flags,4,0⟩

def main (args : List String) : IO Unit := do
  let [old,new] := args | throw (IO.userError "old new")
  IO.println (← IO.ofExcept (inspect (← IO.FS.readBinFile old) (← IO.FS.readBinFile new)))
  -- The later LOAD maps the start of its page before its nominal VA and clears BSS at its file end.
  let a := #[entry 0 4096 9000 9000 5,entry 32 8224 40 100 6]
  let b := #[entry 0 0 13096 13096 5,entry (4096+32) 8224 40 100 6]
  unless (prefixMapping a b 4096 4096).isSome do throw (IO.userError "missing affine proof")
  for (flags,pos,va,len,expected) in [(6,0,8192,32,true),(5,0,8192,32,false),
      (6,71,8263,2,false),(6,72,8264,1,false),(6,72,8264,0,true),(5,0,4096,1,true)] do
    unless filePages a 4096 flags pos va len == expected &&
      filePages b 4096 flags (pos+4096) va len == expected do throw (IO.userError "incorrect page observation")
  let changed := #[b[0],entry (4096+32) 8224 40 100 4]
  unless !(prefixMapping a changed 4096 4096).isSome &&
      !filePages changed 4096 6 4096 8192 32 do throw (IO.userError "changed winning flags")
  unless !filePages a 4096 5 0 0 1 && filePages b 4096 5 0 0 1 do throw (IO.userError "newly mapped prefix")
  unless pageSource a 4096 8264 8265 == some (6,none) && pageSource b 4096 8264 8265 == some (6,none) &&
      pageSource a 4096 50000 50001 == none && pageSource b 4096 50000 50001 == none &&
      pageSource a 4096 8192 8193 == some (6,some 0) && pageSource b 4096 8192 8193 == some (6,some 4096) do
    throw (IO.userError "unmapped, BSS or physical alias")
  let unaligned := #[entry 0 4095 9001 9001 5]
  unless filePages #[entry 0 4096 9000 9000 5] 4096 5 0 4096 1 &&
      !filePages unaligned 4096 5 1 4096 1 && pageSource unaligned 4096 4096 4097 == some (5,some 4096) do
    throw (IO.userError "incongruent one-byte translation")
