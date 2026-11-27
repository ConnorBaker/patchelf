import ElfTheory.Removal
import Editor.Dynamic

open Editor Header ElfTheory

/-- Compare the original subscriptions for the one-byte RUNPATH change. -/
private def check (file : System.FilePath) (pos : Nat) (previousByte : Bool) : IO Unit := do
  let src ← IO.FS.readBinFile file
  let some o := Removal.original? src true | throw (IO.userError "unreadable original")
  let g := o.root
  let target := Area.mk pos 1
  let some small := Removal.subscribers? src g o.rows [target] | throw (IO.userError "missing subscribers")
  let some support := Dynamic.memorySupport src g.programs g.sections | throw (IO.userError "missing support")
  let wide := fileReaders g.programs support.ranges
  let retained := [(pos,ByteArray.mk #[65])]
  let changed := [(pos,ByteArray.mk #[66])]
  unless preserves src small retained && preserves src wide retained &&
      preserves src small changed == previousByte && !preserves src wide changed do
    throw (IO.userError "unexpected original byte permissions")
  for (label,rs) in [("selected",small),("broader",wide)] do
    let nearby := rs.filter (·.overlaps ⟨pos-1,3⟩)
    IO.println s!"{label} intervals {nearby.map (fun a => (a.pos,a.len))}, change {preserves src rs changed}"

def main (args : List String) : IO Unit := do
  let [before,atByte,offset] := args | throw (IO.userError "expected two originals and changed file offset")
  let some pos := offset.toNat? | throw (IO.userError "bad offset")
  check before pos true
  check atByte pos false
