import CountPair
import Patchelf.Elf.MappedPathSet
open Patchelf Elf ClassView StoredNeeded MappedPathSet
private def change (i : Nat) (b : UInt8) : Span × ByteArray := (⟨i,1⟩,⟨#[b]⟩)
private def showC (x : Except String RuntimeNameCounts64) := match x with
  | .error e => e
  | .ok c => s!"{repr c.sysvDeclared}/{repr c.sysvExports}/{repr c.gnuExports}/{c.rela}/{c.jmprel}/{repr c.uses}"
def main (args : List String) : IO Unit := do
  for path in args do
    let src ← IO.FS.readBinFile path
    let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing source")
    let p ← IO.ofExcept (prepare src s 29 true false)
    let some (picked,ws) ← IO.ofExcept (planPathIndices p.format src "$ORIGIN/new".toUTF8 p.sites (fun _ => true) p.fixed p.reads) |
      throw (IO.userError "missing stored name")
    let some (_,idx) := picked.head? | throw (IO.userError "no index")
    let sourceRoles := s.worlds.flatMap Prod.snd
    let check (r : PathNameRole) (bs : ByteArray) (words : Words) rows := do
      let computed := (StoredMeaning.counts bs words s.view r.layers rows idx).map Subtype.val
      let actual := s.view.runtimeNameCounts64 (emit bs words) r.layers (StoredMeaning.planned rows idx)
      return (showC computed,showC actual)
    let rows ← sourceRoles.mapM fun r => check r src ws r.rows
    IO.println s!"{(System.FilePath.mk path).fileName} {rows.length} {repr rows.eraseDups}"
    if path.endsWith "all32.so" then
      let some r := sourceRoles.head? | throw (IO.userError "no mapped role")
      for (label,pos,value) in [("head-null",0x170,0),("head-same",0x170,1),("chain-hash",0x179,0),("unread",0x17c,88)] do
        let pair ← check r src (change pos value :: ws) r.rows
        IO.println s!"{label} {repr pair}"
      let bs := ((src.set! (0xfec0+8) 1).set! (0xfec0+12) 1)
      let extended := r.rows ++ #[(7,0x1fec0),(8,24),(9,24),(0x6ffffff0,8)]
      for (label,words) in [("rela",ws),("ordinal",change (0xfec0+12) 3 :: ws)] do
        let pair ← check r bs words extended
        IO.println s!"{label} {repr pair}"
