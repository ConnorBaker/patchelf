import Patchelf.Main
open Patchelf Elf ClassView OrderedAdd
#eval show IO Unit from do
 for n in ["add-needed-anchor-stripped.first","foreign-tag","no-read","relro-less","relro-more"] do
  let b ← IO.FS.readBinFile ("data/"++n)
  let some a := sourceAnchor b | IO.println s!"{n} no sourceAnchor"; continue
  let v ← IO.ofExcept (view b)
  let some ls := v.i386Pages b | throw (IO.userError "pages")
  let some q := (sourceAnchor (← IO.FS.readBinFile "data/add-needed-anchor-stripped")).map (·.table) | throw (IO.userError "anchor")
  let ar ← IO.ofExcept (v.activeRuntimeRows b a.table.pos a.table.len (some ls))
  let tag := ar.map Prod.fst
  let reads := fun (span : Span) => (fixedRefs v b ls span (·==1)).map (·.map fun r => (String.fromUTF8? r.2).getD "?")
  let spans : List Span := [⟨q.pos,q.len-8⟩,q,⟨q.pos,q.len+8⟩,⟨q.pos-8,q.len+8⟩,⟨q.pos+8,q.len-8⟩]
  let starts := (a.coverage b).bind fun sp => (a.starts b sp).toOption
  IO.println s!"{n} coverage={starts.map (·.map (·.pos))} cells={spans.map (fun s => (traversalAt v b ls s tag a.names).isSome)} fixed={spans.map (fun s => repr (reads s))}"
