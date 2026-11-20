import LargePublic
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.MappedRequirements
def main (args : List String) : IO Unit := do
  let n := ((args.headD "8192").toNat?).getD 8192
  let mut data := ByteArray.emptyWithCapacity (16*n)
  for i in [:n] do
    for j in [:16] do
      data := data.push (if j == 12 && i+1 < n then 16 else 0)
  data := (ByteArray.mk #[1,0,n.toUInt8,(n/256).toUInt8,0,0,0,0,16,0,0,0,0,0,0,0]) ++ data
  let zero : Span := ⟨0,0⟩
  let v : View := ⟨⟨true,false⟩,3,0,zero,zero,zero,#[],#[]⟩
  let layers : List LoadPages := [⟨⟨0,data.size⟩,0,zero,true,true⟩]
  let run := if args[1]? == some "prior" then demandRows else demandRowsFolded
  let q ← IO.ofExcept (run v data layers #[(0x6ffffffe,0)] (ByteArray.mk #[0]))
  IO.println (q.length, q.map (·.requirement.2.length))
