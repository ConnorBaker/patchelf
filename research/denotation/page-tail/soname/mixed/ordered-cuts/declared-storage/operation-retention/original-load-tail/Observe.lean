import Point
open Patchelf.Elf Patchelf.Elf.ClassView LoadTail

/-- Decode one coordinate from the actual sparse ObjectPayload representation. -/
def blockByte (p : ObjectPayload) (i : Nat) : Option UInt8 := do
  if i ≥ p.1 then none else match p.2[i/4096]? with
  | none => some 0
  | some block => block[i%4096]?

def compareAt (b out : ByteArray) (mode : ProgramTableUse) (page : Nat) := do
  let spans := intervals (← view b) b
  let (v,ls,p) ← world b mode page
  let (w,ms,q) ← world out mode page
  let mut count := 0
  let mut first : Option (Nat × Nat × Nat) := none
  let mut data := #[]
  for s in spans do
    let x ← objectPayload v b ls s page
    let y ← objectPayload w out ms s page
    data := data.push (s.pos,s.len,x.2.size,y.2.size)
    if page == 4096 && s.len ≤ 8192 then
      for j in [:s.len] do
        let a ← point b ls (s.pos+j)
        let c ← point out ms (s.pos+j)
        unless blockByte x j == some a && blockByte y j == some c do throw "inconsistent point read"
        unless a == c do
          if first.isNone then first := some (s.pos+j,a.toNat,c.toNat)
          count := count+1
  return ((← agrees b out mode page),p,q,data,count,first)

def collisions (b out : ByteArray) := do
  let (v,oldM,_) ← world b .linuxMain 4096
  let (_,oldO,_) ← world b .glibcOpened 4096
  let (_,newM,_) ← world out .linuxMain 4096
  let (_,newO,_) ← world out .glibcOpened 4096
  let mut first : Option (Nat × Option Nat × Nat × Nat) := none
  let mut count := 0
  let mut reached : Option (Nat × Option Nat × Nat × Nat) := none
  for s in intervals v b do
    if s.len > 8192 then throw "outside finite cross-check"
    for j in [:s.len] do
      let x := s.pos+j
      let i ← initialOffset newM out.size x
      let k ← initialOffset newO out.size x
      let a ← point b oldM x
      let c ← point b oldO x
      if a != c && i == k then
        let row := (x,i,a.toNat,c.toNat)
        if first.isNone then first := some row
        if x == 0x400800 then reached := some row
        count := count + 1
  return (count,first,reached)

def main (args : List String) : IO Unit := do
  let test :: src :: outputs := args | throw (IO.userError "source outputs")
  let b ← IO.FS.readBinFile src
  for dst in outputs do
    let out ← IO.FS.readBinFile dst
    if test == "collision" then
      IO.println s!"{dst} {repr (collisions b out)}"
      continue
    for (name,mode) in [("exec",ProgramTableUse.linuxMain),("open",.glibcOpened)] do
      for page in [4096,8192,16384,32768,65536] do
        IO.println s!"{dst} {name} {page} {repr (compareAt b out mode page)}"
