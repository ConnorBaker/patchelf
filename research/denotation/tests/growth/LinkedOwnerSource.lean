import ElfTheory.TableReplacement
import Editor.Window
import Editor.Frame
open Acquisition Editor.Header ElfTheory ElfTheory.LinkedOwners

def transported (size : Nat) (head : ByteArray) (wanted : List {p : Nat // p+4 ≤ size})
    (src : ByteArray) (ws : Writes) : Except String (List (Site size)) := do
  let groups ← (recordLinks size head wanted).run.run src
  ((groups.flatMapM fun (row,owners) => do
    let pool ← checkedPool (format head) size row
    return owners.map (pool,·)) : Reading _).run.run (View.schedule src ws)

theorem sites_from_original (size : Nat) (head : ByteArray) (wanted : List {p : Nat // p+4 ≤ size})
    (src : ByteArray) (ws : Writes)
    (held : preserves src ((recordLinks size head wanted).run.spans src) ws)
    (room : ∀ a ∈ (recordLinks size head wanted).run.spans src, a.stop ≤ src.size) :
    (sites size head wanted).run.run (emit src ws) = transported size head wanted src ws := by
  simp only [sites,transported,reading_bind,View.schedule_eq]
  rw [(recordLinks size head wanted).run.locality src (emit src ws) fun a mem =>
    OldStorage.emit_keeps src ws _ a held mem (room a mem)]

/-- Replay an acquired original target. The actual runtime route selects the owner words. -/
def checkOwner (src : ByteArray) : Option String := do
  let sub := fun x => if x == "libold.so".toUTF8 then "box".toUTF8 else x
  let i ← TableReplacement.acquire? src (VersionEdit.change sub)
  let head := src.extract 0 64
  let wanted ← (i.original.extra.filter (·.role == .owner)).mapM fun r =>
    if h : r.word.pos+4 ≤ src.size then some (⟨r.word.pos,h⟩ : {p : Nat // p+4 ≤ src.size}) else none
  let some b := ([false,true].findSome? fun moved => TableExtent.acquire? src i.original i.length moved) | none
  let ws := b.schedule src
  let q := (recordLinks src.size head wanted).run
  if bounds : ∀ a ∈ q.spans src, a.stop ≤ src.size then
    if held : preserves src (q.spans src) ws then
      let _certificate := sites_from_original src.size head wanted src ws held bounds
      pure ()
    else none
  else none
  let old := (sites src.size head wanted).run
  let g ← (q.run src).toOption
  let ss ← (transported src.size head wanted src ws).toOption
  return s!"grant=true whole-frame={preserves src (old.spans src) ws} target={b.target.pos}:{b.target.len} row/words={g.map fun (row,os) => (row,os.map Subtype.val)} original={((old.run src).toOption.getD []).map fun (a,p) => (a.val.pos,a.val.len,p.val)} projected={ss.map fun (a,p) => (a.val.pos,a.val.len,p.val)}"

def main (args : List String) : IO Unit := do
  for path in args do IO.println s!"{path}: {checkOwner (←IO.FS.readBinFile path)}"
