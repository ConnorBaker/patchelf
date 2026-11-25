import Editor.Header
open Editor.Header

private def load (n m flags : Nat) : Array Entry := #[⟨0,1,⟨0,n⟩,0,m,flags,4096,0⟩]

private def compare (before after : ByteArray) (n m flags address width : Nat) :=
  keepsInitial (.source before) (.source after) (load n m flags) (load n m flags) 4096 [⟨address,width⟩]

#eval show IO Unit from do
  let a : ByteArray := ⟨#[7,53]⟩
  let b : ByteArray := ⟨#[7,0]⟩
  let eof : ByteArray := ⟨#[7]⟩
  let cases :=
    [("RX partial BSS identical backing",compare a a 1 2 5 1 1,true),
     ("RX partial BSS changed backing",compare a b 1 2 5 1 1,false),
     ("RW partial BSS changed backing",compare a b 1 2 6 1 1,true),
     ("partial EOF equals explicit zero",compare eof b 1 1 4 0 2,true),
     ("partial EOF distinguishes explicit nonzero",compare eof a 1 1 4 0 2,false),
     ("whole page past EOF",compare eof eof 8192 8192 4 4096 1,false),
     ("anonymous BSS after last file page",compare a b 1 8192 5 4096 64,true)]
  for (name,got,want) in cases do
    unless got == want do throw <| IO.userError name
    IO.println s!"{name}: {got}"
