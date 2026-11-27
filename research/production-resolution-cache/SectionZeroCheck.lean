import IndependentFile
import IntervalAssignments
import SectionZero

namespace SectionZeroCheck
open Editor Editor.Header IndependentFile

deriving instance DecidableEq for Area, Entry, Except

private def sameNames? (src dst : ByteArray) :
    Option (PLift (∀ n, Section.named? src n = Section.named? dst n)) :=
  match hs : Section.scope src, hd : Section.scope dst with
  | .ok a,.ok b =>
    if h : SectionZero.labels a = SectionZero.labels b then some ⟨SectionZero.named hs hd h⟩ else none
  | _,_ => none

private def firstName (src : ByteArray) : Option Nat := do
  let (_,ss) ← (Section.rows src false).toOption
  return (← ss[0]?).nameIndex

private def check (src expected : ByteArray) (bad : Bool) : IO Unit := do
  let some g := roots? src | throw (IO.userError "original")
  let some o := bind? g (g.p.file.pos,g.p.va+104) | throw (IO.userError "origins")
  let some external := o.storage? .named | throw (IO.userError "retained readers")
  let sht := o.s.assignment
  let watch := Area.mk (sht.1+3) 1
  let plan := o.plan [] .named external
  let want := target g.b
  unless firstName src == some (if bad then 2^24 else 0) && firstName expected == some 0 &&
      IntervalAssignments.feasible src plan.writes plan.held == !bad do throw (IO.userError "raw SHT")
  for requireZero in [false,true] do for scrub in [false,true] do for retain in [false,true] do
    let ws := o.assignment :: SectionZero.afterName sht :: o.supplied.writes ++
      (if requireZero then [(sht.1,ByteArray.mk #[0,0,0,0])] else []) ++
      (if scrub then [(o.s.selected.file.pos,DedicatedDirectory.blankBytes o.s.selected.file.len)] else [])
    let held := (if retain then [watch] else []) ++ plan.held
    let admitted := IntervalAssignments.feasible src ws held
    unless admitted == !(bad && retain && (requireZero || scrub)) do throw (IO.userError "domain")
    if admitted then
      let out := emit src ws
      let some got := IndependentNote.observe out | throw (IO.userError "note read")
      unless (sameNames? out expected).isSome && got.named == want.named &&
          got.loaderByPage == want.loaderByPage && got.carriers == want.carriers &&
          (firstName out == some 0) == (!bad || requireZero || scrub) &&
          (!retain || watch.bytes out == watch.bytes src) && (!scrub || out == expected) do
        throw (IO.userError "realization")

end SectionZeroCheck

open SectionZeroCheck
def main (args : List String) : IO Unit := do
  let [d] := args | throw (IO.userError "expected directory_aliases fixture directory")
  let read := fun (name : String) => IO.FS.readBinFile (d++"/"++name++".so")
  let a ← read "agrees"
  let b ← read "conflict"
  unless (sameNames? a b).isSome do throw (IO.userError "original named readers")
  check a (← read "agrees-out") false
  check b (← read "conflict-out") true
  let x ← read "strings-agrees"
  let y ← read "strings-conflict"
  let result := fun (f : ByteArray) => ((Editor.Section.named? f ByteArray.empty).toOption.join).map (·.base)
  unless (sameNames? x y).isNone && (result x).isSome && result x != result y do
    throw (IO.userError "aliased section name pool")
  let u ← read "A"
  let v ← read "B"
  unless (Editor.Section.scope u).toOption.map Prod.snd != (Editor.Section.scope v).toOption.map Prod.snd &&
      (sameNames? u v).isSome do throw (IO.userError "unread valid name string")
