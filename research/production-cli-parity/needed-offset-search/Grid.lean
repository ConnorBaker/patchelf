import Patchelf.Elf.StoredNeeded
open Patchelf.Elf Patchelf.Elf.StoredNeeded

private def reference (s : Site) (wanted : Names) := s.codes.find? (fun i => decide (s.names i = some wanted))

def main : IO Unit := do
  let inputs : List ByteArray := [#[],#[0],#[65],#[255],#[0,0],#[65,0],#[65,66,0],
    #[65,66],#[65,0,66],#[65,0,65,0],#[255,65,0],#[65,0,255],#[0,65,66,0]].map ByteArray.mk
  let mut total := 0
  for a in inputs do
    for b in inputs do
      for x in inputs do
        for y in inputs do
          for w in [0,1,4,8] do
            let site : Site := ⟨false,⟨0,w⟩,⟨a⟩,⟨b⟩⟩
            unless reference site (x,y) == site.choose (x,y) do
              throw <| IO.userError "first-code difference"
            total := total + 1
  let pad : ByteArray := ⟨Array.replicate 256 122⟩
  let pool := pad ++ "tail".toUTF8 ++ ⟨#[0]⟩
  for (w,expected) in [(0,none),(1,none),(2,some 256),(8,some 256)] do
    let site : Site := ⟨true,⟨0,w⟩,⟨pool⟩,⟨pool⟩⟩
    unless site.choose ("tail".toUTF8,"tail".toUTF8) == expected do
      throw <| IO.userError "code width difference"
  IO.println s!"{total} pool/name/width tuples and 4 late-code boundaries"
