import Stored
open Patchelf.Elf ClassView StoredNeeded StoredRunpath RetagPackage PackageRpath.Action PackageRpath.Stored

def trial (src : ByteArray) : Except String (String × ByteArray × Option ByteArray) := do
  let ⟨(),old,r⟩ ← original src
  let some (v,i) := lastPath r.rows | throw "no path"
  let s := indexSite r i
  let w := "Z".toUTF8
  let some first := choose s w v.2 | throw "no selection"
  let later := v.2+256
  let some g := setLastString? (old.map PackageRpath.promote) 15 w | throw "no goal"
  let p := plan r i v.2 first
  let q := plan r i v.2 later
  let t := [⟨s.word.pos,1⟩]
  let b := emit src q.words
  let read := RetagPackage.read b
  let linked := RetagPackage.linkedRead b
  let result := match PackageRpath.Stored.construct src w with | .ok _ => "ok" | .error e => e
  let observation := fun f => ((fetch ⟨s.word.pos,1⟩).run f).toOption.map (fun (v,_) => v.data.toList)
  return (s!"value={v.2} first={first} later={later} same={(s.names first == s.names later)} frame1={decide (Licensed src p.words (p.frame r))} frame2={decide (Licensed src q.words (q.frame r))} first-low={decide (Licensed src p.words t)} later-low={decide (Licensed src q.words t)} later-all={decide (Enabled r q g w)} both-fresh={read.toOption == some g && linked.toOption == some g} source-byte={repr (observation src)} first-byte={repr (observation (emit src p.words))} later-byte={repr (observation b)} result={result}",b,(PackageRpath.Stored.construct src w).toOption.map (·.val))

def main (args : List String) := args.forM fun f => do
  let src ← IO.FS.readBinFile f
  let (log,b,out) ← IO.ofExcept (trial src)
  IO.println s!"{f} {log}"
  IO.FS.writeBinFile (f++".later") b
  if let some won := out then IO.FS.writeBinFile (f++".selected") won
