import Observed
import Lean
open Lean Elab Term Meta
elab "hidden% " term:ident " from " mod:ident : term => do
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod.getId term.getId)
open Editor Header WindowFile

def main (args : List String) : IO Unit := do
  let [file,expected] := args | throw (IO.userError "INTERP-SET ORIGINAL, ORDINARY OUTPUT")
  let initial ← IO.FS.readBinFile file
  let name := "/foo:/bar:/xxxxxxxxxxxxxxx".toUTF8
  for (idx,dep) in [(16,"libc.so.6"),(18,"bc.so.6"),(0,"")] do
    let src := initial.set! 1064 idx.toUInt8
    let v ← IO.ofExcept ((hidden% Editor.Dynamic.image from Editor.Dynamic) src)
    let pool := (hidden% Editor.Dynamic.Image.pool from Editor.Dynamic) v
    let clean : 0 ∉ name.data := by decide +kernel
    let p := StringPool.internAt pool 0 name clean
    let ws ← IO.ofExcept ((hidden% Editor.Dynamic.place from Editor.Dynamic) v src p.bytes (some 4096))
    let d := ((hidden% Editor.Dynamic.Image.dynamic from Editor.Dynamic) v).file
    let projected := ws.foldl put (original src)
    let f := Header.format src
    let words ← IO.ofExcept (Dynamic.wordsIn f (projected.read d.pos d.stop))
    let raw := Dynamic.prefixBytes f [(29,p.index)] (projected.read d.pos (d.pos+words.length*(2*f.width)))
    let i := ws.findIdx (fun w => w.1 == src.size)
    let some w := ws[i]? | throw (IO.userError "missing appended assignment")
    let lead := w.2.extract 0 (w.2.size-p.bytes.size)
    unless lead++p.bytes == w.2 do throw (IO.userError "pool was not the appended suffix")
    let before := ws.take i
    let after := ws.drop (i+1) ++ [(d.pos,raw)]
    let r ← IO.ofExcept (atPool src lead p w.1 before after)
    let _ ← IO.ofExcept (observed src lead p 29 w.1 before after)
    let out := emit src (ws ++ [(d.pos,raw)])
    let old ← IO.ofExcept (Dynamic.observe src)
    let roles ← IO.ofExcept (Dynamic.observe out)
    unless roles == (.dynamic 29,name)::old do throw (IO.userError "changed role")
    unless (← IO.ofExcept (Dynamic.read out)) == [(29,name),(1,dep.toUTF8)] do throw (IO.userError "changed dependency")
    unless (← IO.ofExcept (Dynamic.prependNames src 29 [name] (some 4096))) == out do throw (IO.userError "public output mismatch")
    unless idx != 16 || out == (← IO.FS.readBinFile expected) do throw (IO.userError "ordinary output mismatch")
    unless !(atPool src lead p w.1 before (after++[(r.site.entry.file.pos+p.index,"!".toUTF8)])).isOk do
      throw (IO.userError "subsequent overlapping write accepted")
    let alternate := if idx == 0 then 15 else 17
    let changed := after ++ [(d.pos+12,f.encode alternate f.width)]
    let alt := emit src (before ++ (w.1,lead++p.bytes)::changed)
    unless !(observed src lead p 29 w.1 before changed).isOk &&
        (((← IO.ofExcept (Dynamic.read alt)) == (← IO.ofExcept (Dynamic.read out))) == (idx == 0)) do
      throw (IO.userError "changed index discriminator")
    let wrongSymbol := after ++ [(520,f.encode 31 f.width)]
    let _ ← IO.ofExcept (observed src lead p 29 w.1 before wrongSymbol)
    let alias := emit src (before ++ (w.1,lead++p.bytes)::wrongSymbol)
    unless (← IO.ofExcept (Dynamic.read alias)) == (← IO.ofExcept (Dynamic.read out)) &&
        (← IO.ofExcept (Dynamic.observe alias)) != roles do throw (IO.userError "symbol scope")
    IO.println s!"old pool={pool.size} new={p.bytes.size}, chosen={p.index}, fresh .dynstr={r.site.entry.file.pos}, retained index={idx} spells {dep}, roles={roles.length}, edit={d.pos}+{raw.size}, wrote={out.size}, overlap refused"
