import Planner
open Patchelf Elf ClassView StoredSuffix

def main : IO Unit := do
  let name := "x".toUTF8
  let fld : Span := ⟨8,8⟩
  let plain := fun (b : Array UInt8) (n : Nat) => PathIndex.mk fld ⟨⟨b⟩⟩ n none
  let a := plain #[120,0,112,120,0,120,0] 2
  let b := { a with old := 5 }
  let raw : ByteArray := ⟨#[120,0,66]⟩
  let c := plain #[120,0,65,0,120,0,66,0] 1
  let counted := { c with counted := some raw }
  let disagree := plain #[120,0,65,0,121,0,66,0] 1
  let rows := [("earlier duplicate",PathIndex.choose #[a] name a,some 0),
    ("original preferred",PathIndex.choose #[b] name b,some 5),
    ("C string only",PathIndex.choose #[c] name c,some 0),
    ("counted and C co-owner",PathIndex.choose #[counted,c] name c,some 4),
    ("distinct pools conflict",PathIndex.choose #[counted,disagree] name counted,none)]
  unless a.pool.lookup 2 == some "px".toUTF8 && PathIndex.fits #[a] name fld 3 do
    throw (IO.userError "suffix should be present even when not selected")
  for (label,found,want) in rows do
    unless found == want do throw (IO.userError label)
    IO.println s!"{label}: {repr found}"
