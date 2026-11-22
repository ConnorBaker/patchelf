import LayoutCommit
open Patchelf Elf ClassView Encoder StoredPolicy LayoutOS

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "source")
  let b ← IO.FS.readBinFile file
  let pe ← IO.ofExcept ((parse b).mapError reprStr)
  let q ← IO.ofExcept (originalTable b "$ORIGIN/../lib".toUTF8 pe.elf)
  let t := q.val
  let os := (← IO.ofExcept (osPathPayloads b))
  let v ← IO.ofExcept (projected t)
  let some eh := v.segments.find? (·.kind==0x6474e550) | throw (IO.userError "no unwind registration")
  let owners := t.sections.zipIdx.toList.filter fun (sec,_) => sec.type==Layout.ShType.SHT_PROGBITS
  let some early := owners.head? | throw (IO.userError "missing first PROGBITS")
  let some late := owners.getLast? | throw (IO.userError "missing last PROGBITS")
  for (sec,i) in [early,late] do
    for (pos,mutate) in [(43,false),(eh.file.pos,false),(eh.file.pos,true)] do
      let byte := (window (encodedFileSize t) (writes t) pos (pos+1))[0]!
      let replacement := if mutate then byte ^^^ 1 else byte
      let altered := { sec with offset := ⟨pos⟩, content := .raw Layout.ShType.SHT_PROGBITS (by decide) ⟨#[replacement]⟩ }
      let u := { t with sections := t.sections.set! i altered }
      let probed := qualify b u
      let wire := (← IO.ofExcept (osPathPayloads (encodeBody u)))==os
      IO.println s!"section {i} assigned {pos}={replacement}, old {byte}, all disjoint {decide u.spliceRegionsDisjoint}, metadata visible {decide (properties u)}, actual OS agrees {wire}, qualification {match probed with | .ok _ => "accepted" | .error why => why}"
