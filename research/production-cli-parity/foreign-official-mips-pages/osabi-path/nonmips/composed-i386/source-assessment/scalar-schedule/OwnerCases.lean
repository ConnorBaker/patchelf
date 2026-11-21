import Owners
open Patchelf Elf ClassView StoredNeeded PoolAppend.SymbolOwners

def main (args : List String) : IO Unit := do
  let src := (← IO.FS.readBinFile args.head!).set! 7 3
  let v ← IO.ofExcept (view src)
  let pool ← IO.ofExcept (v.section src ".dynstr")
  let idx ← IO.ofExcept (uniqueIndex v.sections (· == pool) "pool")
  let moved : Move := ⟨idx,pool,⟨1336,87⟩,0x8048538,pool.file.bytes src ++ "$ORIGIN/libs".toUTF8.push 0⟩
  let symtab ← IO.ofExcept (v.section src ".symtab")
  let f := v.format
  let base := symtab.file.pos + 7*f.symbol.size
  let word := f.symbol.locate .value base
  for (label,moves,addr) in [("one",#[moved],moved.addr),
     ("first",#[moved,{moved with addr:=moved.addr+8}],moved.addr),
     ("reverse",#[{moved with addr:=moved.addr+8},moved],moved.addr+8)] do
    let ⟨ws,_⟩ ← IO.ofExcept (admit v src moves)
    unless ws.map Prod.fst==[word] do throw (IO.userError "expected one source owner")
    for prior in [src, ByteArray.mk (Array.replicate src.size 165)] do
      let direct ← IO.ofExcept (transportOwners v src prior moves)
      unless direct==emit prior ws && f.field direct f.symbol base .value==addr do
        throw (IO.userError "owner assignment mismatch")
    IO.println s!"{label} owner={word.pos} width={word.len} newVA={addr}"
  for (label,k,n) in [("incompatible-kind",Slot.info,1),("live-object",Slot.fileSize,1),
      ("wrong-referent",Slot.value,pool.addr+1)] do
    let bad ← IO.ofExcept (f.put src f.symbol base k n)
    let why := "unhandled symbolic reference to moved storage"
    match admit v bad #[moved],transportOwners v bad bad #[moved] with
    | .error a,.error b =>
      unless a==why && b==why do throw (IO.userError "wrong reason")
      IO.println s!"{label} {why}"
    | _,_ => throw (IO.userError "expected owner refusal")
