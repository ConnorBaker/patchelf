import FixedChain
open Patchelf Elf CLI ClassView OrderedAdd
def main (args : List String) : IO Unit := do
  let [file,dir] := args | throw (IO.userError "expected original and output directory")
  let src ← IO.FS.readBinFile file
  let raw := ByteArray.mk #[255,110]
  let xs ← IO.ofExcept (Reissue.fromOriginal src [raw,raw])
  let expected ← ["one","repeat"].mapM (fun label => IO.FS.readBinFile (System.FilePath.mk (dir++"/counted-"++label)))
  unless xs.val == expected do throw (IO.userError "fixed-span chain differs from ordinary outputs")
  let (q,_) ← IO.ofExcept (Reissue.base src)
  let got ← IO.ofExcept (Reissue.readAt xs.val.getLast! q)
  unless (got.map Prod.snd).toList.take 2 == [raw,raw] do throw (IO.userError "fixed span lost a raw spelling")
  IO.println s!"original VA={q.pos} size={q.len} first two names are FF6E"
