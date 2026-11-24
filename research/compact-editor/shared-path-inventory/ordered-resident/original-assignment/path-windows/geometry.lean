import GeometryBridge
import EarlierFit
import WheelFile
open Editor Header Dynamic FileReading
open private Image Image.active Row.tag Row.value image from Editor.Dynamic
#eval show IO Unit from do
  let dir := (← IO.getEnv "CASE_DIR").get!
  let src ← IO.FS.readBinFile (dir++"/importer.src")
  let mid ← IO.FS.readBinFile (dir++"/importer.mid")
  let final ← IO.FS.readBinFile (dir++"/importer.out")
  let args := (← IO.FS.readFile (dir++"/importer.args")).splitOn "\n"
  let path := args[5]!
  let req := setSearchPath true path.toUTF8
  let some a := EarlierFit.certify src req 15 | throw (IO.userError "original forced construction")
  let some b := FitPath.certify src req 15 | throw (IO.userError "proposed forced construction")
  let some w := Wheel.construct src "engine.so" args[1]! args[2]! path | throw (IO.userError "proposed wheel")
  unless a.val == b.val && b.val == w.firstWrites && emit src w.firstWrites == mid &&
    emit mid w.secondWrites == final do throw (IO.userError "changed package publication")
  let [(p,_),(q,raw)] := a.val | throw (IO.userError "two normal writes")
  let some g := geometryFromSource src p 15 q raw | throw (IO.userError "ordinary original retag")
  let c := g.val
  IO.println s!"ordinary: first writes {a.val.map (fun (i,b) => (i,b.size))}, second writes {w.secondWrites.map (fun (i,b) => (i,b.size))}; old path counts {((Image.active c.before).map Row.tag).count 29},{((Image.active c.before).map Row.tag).countP (fun t => t == 15 || t == 29)}, new {((Image.active c.after).map Row.tag).count 29},{((Image.active c.after).map Row.tag).countP (fun t => t == 15 || t == 29)}"
  let o := p+(format src).width
  let original := src[o]!
  for (which,operand,expected) in [("identity",original,true),("neighbor",original+1,false)] do
    let raw := ByteArray.mk #[operand]
    let writes := ForcedGeometry.writes src p 15 o raw
    let older := ForcedGeometry.certify src p 15 o raw
    let some now := Wheel.predicted src writes | throw (IO.userError "geometry missing")
    let seen := (Image.active now.val).filterMap fun r => if Row.tag r == 15 then some (Row.value r) else none
    unless older.isSome == expected && seen == [operand.toNat] do throw (IO.userError "reader and source disagree")
    IO.println s!"{which} operand {operand}; original retag {older.isSome}; projected geometry {seen}; path {(printPath? (emit src writes)).toOption.join.map (String.fromUTF8! ·)}"

#eval show IO Unit from do
  let d := (← IO.getEnv "ZDIR").get!
  let src ← IO.FS.readBinFile (d++"/libz.source")
  let out ← IO.FS.readBinFile (d++"/libz.edited")
  let req := setSearchPath true "$ORIGIN".toUTF8
  let old := EarlierFit.certify src req 15
  let new := FitPath.certify src req 15
  IO.println s!"Nix zlib: prior {old.map (fun a => a.val.map (fun (p,b) => (p,b.size)))}, trial {new.isSome}"
  let some o := old | throw (IO.userError "old refused")
  let some n := new | throw (IO.userError "new refused")
  unless o.val.length == 2 && o.val == n.val && emit src o.val == out do throw (IO.userError "different publication")
