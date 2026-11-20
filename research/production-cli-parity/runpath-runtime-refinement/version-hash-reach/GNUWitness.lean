import ReachFields
open Patchelf.Elf Patchelf.Elf.ClassView SourceRole Patchelf.Research.HashReach

def main (args : List String) : IO Unit := do
  let [file,s,b,k] := args | throw (IO.userError "FILE TERMINAL BUCKET ORDINAL")
  let some stop := s.toNat? | throw (IO.userError "invalid terminal")
  let some bucket := b.toNat? | throw (IO.userError "invalid bucket")
  let some ordinal := k.toNat? | throw (IO.userError "invalid ordinal")
  let bs ← IO.FS.readBinFile file
  let v ← IO.ofExcept (view bs)
  let some layers := v.i386Pages bs | throw (IO.userError "unsupported mapped source")
  let origins ← IO.ofExcept (v.i386ProgramRoles bs layers)
  for origin in origins do
    let ⟨(_,rows),hd⟩ ← IO.ofExcept (attachSource (v.mappedDynamic bs layers origin))
    let ⟨presentGNU⟩ ← IO.ofExcept (sourceFact (present rows 0x6ffffef5 = true))
    let ⟨address,ga⟩ ← IO.ofExcept (attachSource (select rows 0x6ffffef5))
    let ⟨stride,hz⟩ ← IO.ofExcept (attachSource (select rows 11))
    let ⟨⟨counted,inside⟩⟩ ← IO.ofExcept (certifyGNU v.format (v.runtimeBytes (some layers) bs)
      address (bs.size/stride) stop bucket ordinal)
    let q ← IO.ofExcept (qualifyAt v bs layers origin)
    have _backed := gnu_field q hd hz presentGNU ga counted inside
    IO.println s!"origin={origin} GNU bound={stop+1} reached={ordinal} names={q.table.names.size} index bytes={q.table.indices.size}"
