import OneRel
open Patchelf.Elf Patchelf.Elf.ClassView

private def readOK (r : Except String α) : Except String {x // r = .ok x} :=
  match r with | .ok x => .ok ⟨x,rfl⟩ | .error e => .error e

def checked (v : View) (bs : ByteArray) (ls : List LoadPages) (rs : Array (Nat × Nat)) :
    Except String {observed : Array (Nat × ByteArray × Array Nat) //
      v.observeRelocationRows bs (some ls) rs (fun _ addr t _ => (addr,t.records,t.relativeAddends)) = .ok observed} := do
  let some (_,addr) := rs.find? (·.1 == 17) | throw "no REL"
  let ⟨bytes,dataRead⟩ ← readOK (v.runtimeBytes (some ls) bs addr 8)
  let a := v.format.read bytes 0 4
  let ⟨b0,o0⟩ ← readOK (initialOffset ls bs.size a)
  let ⟨b1,o1⟩ ← readOK (initialOffset ls bs.size (a+1))
  let ⟨b2,o2⟩ ← readOK (initialOffset ls bs.size (a+2))
  let ⟨b3,o3⟩ ← readOK (initialOffset ls bs.size (a+3))
  if h : v.format.word = 4 ∧ rs.filter (·.1 == 7) = #[] ∧ rs.filter (·.1 == 17) = #[(17,addr)] ∧
    rs.filter (·.1 == 18) = #[(18,8)] ∧ rs.filter (·.1 == 19) = #[(19,8)] ∧
    rs.filter (·.1 == 23) = #[] ∧ rs.filter (·.1 == 36) = #[] ∧
    rs.filter (·.1 == 0x6ffffffa) = #[(0x6ffffffa,1)] ∧
    bytes.size = 8 ∧ v.format.read bytes 4 4 % 256 = 8 ∧ a+4 ≤ 2^32 then
    return ⟨_,by
      obtain ⟨word,r7,r17,r18,r19,r23,r36,count,width,typ,bound⟩ := h
      exact v.one_rel bs ls rs addr a bytes b0 b1 b2 b3 _ word r7 r17 r18 r19 r23 r36 count
        dataRead width typ rfl bound o0 o1 o2 o3⟩
  else throw "outside the one-record REL/RELCOUNT1 profile"

def main (paths : List String) : IO Unit := do
  for path in paths do
    let bs ← IO.FS.readBinFile path
    let r : Except String _ := do
      let v ← view bs
      let some ls := v.i386Pages bs | throw "expected i386"
      (← v.i386ProgramRoles bs ls).mapM fun origin => do
        let (table,rows) ← v.mappedDynamic bs ls origin
        let checked ← checked v bs ls rows
        return (origin,table,checked.val.map fun (addr,raw,adds) => (addr,raw.data.toList,adds.toList))
    IO.println s!"{System.FilePath.fileName path} {repr r}"
