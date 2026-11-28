import RegisteredWire
import ElfPairExtent

open ElfTheory PathRole

private def path := "/foo:/bar:/xxxxxxxxxxxxxxx".toUTF8
private def interp := "/lib/ld-linux-aarch64.so.1".toUTF8
private def same (b : ByteArray) : Interpreters := (some b,some b,some b)

private def answers (src out : ByteArray) (demand : Option Interpreters) := do
  let o ← Removal.original? src true
  return (← read out demand) == target o path demand

private def freshInterps (file : ByteArray) : IO Interpreters := do
  let some f := Removal.original? file true | throw (IO.userError "missing original")
  let names := interpreters file f.root.programs
  unless names.2.2 == (Editor.Interpreter.mappedName file).toOption do throw (IO.userError "affine shortcut differs")
  return names

private def proofAt (src : ByteArray) (va : Nat) (name : ByteArray) : Bool := Id.run do
  let some p := FirstPath.choose? src path [⟨va,name.size+1⟩] | return false
  let some ⟨_,pub⟩ := p.certificate? | return false
  if h : p.permitted ∧ lastVA p.original.root.programs = some va ∧
      (Editor.Header.pageSizes.filter (Editor.Header.compatible p.programs)) ≠ [] ∧
      0 ∉ name.data ∧ va+name.size < 256^4 ∧ subscribed p va name then
    have := registered_of_subscribed p h.1 pub h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
    return true
  return false

def main (args : List String) : IO Unit := do
  if let ["emit-pair", src, dest] := args then
    let some out := ElfPairExtent.edit? (← IO.FS.readBinFile src) path interp
      | throw (IO.userError s!"paired writer refuses {src}")
    IO.FS.writeBinFile dest out
    return
  if let ["kernel",file,want] := args then
    let bytes ← IO.FS.readBinFile file
    let answer := Interpreter.readFile bytes.data.toVector
    let expected := if want == "-" then none else some want.toUTF8.data.toList
    unless answer == expected do throw (IO.userError s!"kernel pathname on {file}")
    return
  if let ["fresh",src,out,name] := args then
    unless answers (← IO.FS.readBinFile src) (← IO.FS.readBinFile out) (some (same name.toUTF8)) == some true do
      throw (IO.userError "expected all enrolled fresh answers")
    return
  if args == ["emit"] then
    for src in ["stock","word","roles"] do
      let some out := ElfPairExtent.edit? (← IO.FS.readBinFile src) path interp
        | throw (IO.userError s!"pair refuses {src}")
      IO.FS.writeBinFile (src++".pair") out
    return
  for (src,out,demand,ok) in [("stock","fixed",none,true),("stock","stock.pair",some (same interp),true),
      ("word","word.pair",some (same interp),true),("roles","roles.pair",some (same interp),false),
      ("roles","transferred",some (same interp),true),("roles","mapped-alias",some (same interp),false),
      ("roles","mapped-alias",none,true)] do
    unless answers (← IO.FS.readBinFile src) (← IO.FS.readBinFile out) demand == some ok do
      throw (IO.userError s!"wrong role answers for {out}")
  let raw := fun (bs : Array UInt8) => some (ByteArray.mk bs)
  let alias ← freshInterps (← IO.FS.readBinFile "mapped-alias")
  unless alias == (some interp,some interp,raw #[1]) do throw (IO.userError "mapped discriminator")
  unless proofAt (← IO.FS.readBinFile "stock") 0x400154 "/lib/ld.so.1".toUTF8 do
    throw (IO.userError "stock registered wire not source-certified")
  for src in ["old-registered","agree-registered"] do
    let before ← IO.FS.readBinFile src
    let after ← IO.FS.readBinFile (src++".set")
    let some p := FirstPath.choose? before path | throw (IO.userError s!"refused {src}")
    let old ← freshInterps before
    let next ← freshInterps after
    unless p.output == after && p.certificate?.isSome && (Addition.setPath? before path false).isNone &&
        next.1 == old.1 && next.2.1 == old.2.1 && old.2.2 == raw #[168,3,64] && next.2.2 == raw #[10,32,64] &&
        (src != "agree-registered" || old == same ⟨#[168,3,64]⟩) &&
        answers before after none == some true && answers before after (some old) == some false &&
        (FirstPath.choose? before path [⟨0x4001e4,4⟩]).isNone &&
        (FirstPath.choose? before path [⟨0x4001e7,1⟩]).isSome do throw (IO.userError src)
  IO.println "Singleton publication, fixed/moved directories, split section roles and both original-name subscribers checked."
