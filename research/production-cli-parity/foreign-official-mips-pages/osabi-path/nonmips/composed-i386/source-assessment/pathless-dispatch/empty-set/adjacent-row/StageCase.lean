import Adjacent
import Patchelf.CLI.Flags
open Patchelf Elf ClassView CLI I386Adjacent
private def stageReads (src : ByteArray) := do
  let v ← view src
  let stage ← setClassOsAbi v src 3
  let s ← view stage
  let claim ← acquire stage
  let out := claim.bytes
  let u ← view out
  let dyn ← s.section stage ".dynamic"
  let newDyn ← u.section out ".dynamic"
  let l ← s.format.rows stage dyn.file
  let l' ← u.format.rows out newDyn.file
  let some pages := s.i386Pages stage | throw "no old page read"
  let some pages' := u.i386Pages out | throw "no new page read"
  let roles ← (← s.i386ProgramRoles stage pages).mapM (s.mappedDynamic stage pages ·)
  let roles' ← (← u.i386ProgramRoles out pages').mapM (u.mappedDynamic out pages' ·)
  let sameNames := (← v.stringRoles src pathStringTag) == (← s.stringRoles stage pathStringTag) &&
    (← s.stringRoles stage pathStringTag) == (← u.stringRoles out pathStringTag)
  let objects := (← i386PathObjects src) == (← i386PathObjects out)
  let imports := (← i386Imports src) == (← i386Imports out)
  need (l == l' && roles == roles' && sameNames && objects && imports &&
    (retainRuntimeRelocations src out).isOk && (← osPathPayloads src) == (← osPathPayloads out))
    "a selected source observation changed"
  return (l.size,roles.length,dyn.file.len,newDyn.file.len,claim.words.map (fun (w : Span × ByteArray) => (w.1.pos,w.1.len)))
def main (args : List String) : IO Unit := do
  for p in args do IO.println s!"{p}: {repr (stageReads (← IO.FS.readBinFile p))}"
#print axioms I386Adjacent.existing
#print axioms I386Adjacent.Claim.fields
