import CleanRelocations
import CounterProbe
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded Moved
def main (args : List String) : IO Unit := do
  let src ← IO.FS.readBinFile args[0]!
  if args[1]? == some "--field-object" then return ← Moved.fieldObject src
  let raw := "$ORIGIN/../lib".toUTF8
  let r ← IO.ofExcept (qualify src raw)
  let ⟨fresh,_⟩ ← IO.ofExcept r.reopen
  let oldDecl ← IO.ofExcept (pathObjects src r.before)
  let postDecl ← IO.ofExcept (FixedOrigin.Objects.acquire r.file.size (r.file.field fresh.view.format) fresh)
  let (_,a) :: _ := r.before.worlds | throw (IO.userError "no source worlds")
  let (_,b) :: _ := fresh.worlds | throw (IO.userError "no projected worlds")
  let x :: _ := a | throw (IO.userError "no original roles")
  let y :: _ := b | throw (IO.userError "no projected roles")
  let mapped ← IO.ofExcept (Moved.runtime r.file fresh y)
  let some obj := oldDecl.find? fun o => o.memory.len≥4 && o.memory.len≤512 &&
    o.file.any (fun f => (f.bytes src).data.any (·!=0)) | throw (IO.userError "no nonzero data object")
  let some obj' := postDecl.find? (fun o => o.table == obj.table && o.symbol == obj.symbol) |
    throw (IO.userError "object ordinal lost")
  let ⟨payload,_⟩ ← IO.ofExcept (Moved.Objects.payload r r.before.view fresh.view x.layers y.layers obj.memory obj'.memory)
  IO.println s!"declared {oldDecl.length}→{postDecl.length}; first projected role runtime objects {mapped.length}; proved initialized value at ({obj.table},{obj.symbol}), VA {obj.memory.pos}→{obj'.memory.pos}, size {payload.1}"
  let ⟨_⟩ ← IO.ofExcept (Moved.Relocations.retained r)
  IO.println "source-projected fresh roles accepted; source-elected nominal REL/RELA/PLT transport accepted"
  let full := r.combinedWords
  let shift := full.find? fun (s,b) => s.pos ≤ 997918 && 997918 < s.pos+b.size && b[997918-s.pos]? != assigned full 997918
  let old ← IO.ofExcept (initialObjects src)
  let some role ← IO.ofExcept (pathNameSource r.clean) | throw (IO.userError "missing clean source")
  IO.println s!"words {r.priorWords.length}+{r.words.length}; cleanup stage globally licensed {(Licensed r.middle r.words r.protectedRanges |> decide)}, flattened global license even with no reads {decide (Licensed src full [])}; overwritten witness {shift.map (fun (s,b) => (s.pos,b[997918-s.pos]?,assigned full 997918))}"
  let bad := r.clean.set! 45752 (r.clean[45752]! ^^^ 1)
  for (n,b) in [("raw",r.middle),("clean",r.clean),("changed RELA addend",bad),("changed st_info",r.clean.set! 1049348 1)] do
    let some t ← IO.ofExcept (pathNameSource b) | throw (IO.userError "missing fresh target")
    let objects ← IO.ofExcept (initialObjects b)
    let rel := retainRuntimeRelocations src b
    let checked := (checkElected src r.before t raw true b).map ByteArray.size
    IO.println s!"{n} full names match clean {t.meaning == role.meaning}; full objects equal {old == objects}; reloc {repr rel}; check {repr checked}"
