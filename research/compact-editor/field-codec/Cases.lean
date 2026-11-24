import Editor.Header
open Editor.Header
def showRead (r : Except String Nat) := match r with | .ok n => toString n | .error e => e
def main : IO Unit := do
  let bytes := ByteArray.mk #[0x80,0xff,0,1,0xaa,0x20,0,0,3,0xee]
  for big in [false,true] do
    let f : Format := ⟨true,big⟩
    for w in List.range 12 do
      for o in ((List.range 12 ++ [2^80]) : List Nat) do
        IO.println (showRead (f.read bytes o w))
      for n in ([0,1,255,256,256^w-1,256^w,256^w+1,2^79+0xa9f3] : List Nat) do
        let encoded := f.encode n w
        IO.println (toString encoded.data)
        IO.println (showRead (f.read (ByteArray.mk #[99]++encoded++ByteArray.mk #[33]) 1 w))
