module
public import Patchelf.Elf.MappedPathSet
@[expose] public section
open Patchelf.Elf Patchelf.Elf.ClassView

def main (args : List String) : IO Unit := do
  let n := ((args.headD "1024").toNat?).getD 1024
  let mut data := ByteArray.emptyWithCapacity (16*n+17)
  for i in [:n] do
    for j in [:16] do
      data := data.push (if j == 12 && i+1 < n then 16 else 0)
  data := (ByteArray.mk #[1,0,n.toUInt8,(n/256).toUInt8,0,0,0,0,16,0,0,0,0,0,0,0]) ++ data
  data := data.push 66
  let zero : Span := ⟨0,0⟩
  let v : View := ⟨⟨true,false⟩,3,0,zero,zero,zero,#[],#[]⟩
  let layers : List LoadPages := [⟨⟨0,data.size⟩,0,zero,true,true⟩]
  let r : PathNameRole := ⟨⟨0,16⟩,0,layers,#[(0x6ffffffe,0)],ByteArray.mk #[0],#[],#[]⟩
  let s : PathNameSource := ⟨v,#[],#[],[(4096,[r])]⟩
  let (names,reads) ← IO.ofExcept (MappedPathSet.versionResources data s)
  let equal := decide (StoredNeeded.Licensed data [(⟨0,1⟩,ByteArray.mk #[1])] reads)
  let conflict := decide (StoredNeeded.Licensed data [(⟨0,1⟩,ByteArray.mk #[0])] reads)
  let free := decide (StoredNeeded.Licensed data [(⟨data.size-1,1⟩,ByteArray.mk #[67])] reads)
  unless equal && !conflict && free do throw <| IO.userError "write capability changed"
  IO.println (n,names.length,reads.length,reads.foldl (fun n s => n+s.len) 0,equal,conflict,free)
