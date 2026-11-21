import Retained
open Patchelf.Elf ClassView StoredNeeded StoredRunpath PackageRpath.Action

def main (args : List String) : IO Unit := do
  let [input,output] := args | throw (IO.userError "expected installed duplicate-RUNPATH Bash fixture")
  let src ← IO.FS.readBinFile input
  let wanted := "$ORIGIN/../lib".toUTF8
  let ⟨(),_,r⟩ ← IO.ofExcept (original src)
  let out ← IO.ofExcept (construct src wanted)
  IO.FS.writeBinFile output out.val
  let ws := tagWords r.head r.rows
  let [(first,_),(_,_)] := ws | throw (IO.userError "expected two changed tag words")
  let ((),trace) ← IO.ofExcept ((noRuntimeCache src.size).run src)
  unless decide (Licensed src ws trace) do throw (IO.userError "cache observation not licensed")
  let ((),again) ← IO.ofExcept ((noRuntimeCache out.val.size).run out.val)
  unless trace == again do throw (IO.userError "cache selection trace changed")
  let obs := fun s file => (fetch s).run file
  let (tag,changed) ← IO.ofExcept (obs first src)
  let (fresh,_) ← IO.ofExcept (obs first out.val)
  unless !decide (Licensed src ws changed) && tag == encode r.head.v.format first.len 29 &&
      fresh == encode r.head.v.format first.len 15 do throw (IO.userError "changed tag control")
  let high : Span := ⟨first.pos+1,first.len-1⟩
  let (before,kept) ← IO.ofExcept (obs high src)
  let (after,_) ← IO.ofExcept (obs high out.val)
  unless decide (Licensed src ws kept) && before == after && high.len == 7 do
    throw (IO.userError "equal-byte overlap control")
  IO.println s!"cache absent before/after, licensed {trace.length}-span trace; original tag 29 changed to 15; overlapping {high.len}-byte query retained"
