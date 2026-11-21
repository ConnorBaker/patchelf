import Patchelf.Elf.ClassPathSlot
open Patchelf Elf ClassView

private def observations (src out text : ByteArray) := (do
  let v ← view src
  let w ← view out
  let refs ← v.dynamicStrings src
  let exp := refs.map fun (k,s) => if pathTag k then (15,text) else (k,s)
  let wanted := some fun (rs : Array (Nat × ByteArray)) =>
    rs.map fun (k,s) => if pathTag k then (15,text) else (k,s)
  let old ← mipsPathResidual v src (← v.section src ".dynamic") (← v.section src ".dynstr")
  let fresh := (do mipsPathResidual w out (← w.section out ".dynamic") (← w.section out ".dynstr"))
  let versions ← mipsPathVersions src
  let objects ← mipsPathObjects src
  let eqv := fun {α} [BEq α] (x : Except String α) (y : α) => x.toOption == some y
  return [("linked",eqv (w.dynamicStrings out) exp),("runtime",eqv (runtimeStrings w out) exp),
    ("roles",(retainMipsRoles src out wanted).isOk),("versions",eqv (mipsPathVersions out) versions),
    ("residual",eqv fresh old),("objects",eqv (mipsPathObjects out) objects),
    ("relocs",(retainRuntimeRelocations src out).isOk)] : Except String (List (String × Bool)))

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "input")
  let src ← IO.FS.readBinFile file
  let text := "/nonexistent:$ORIGIN/libs".toUTF8
  let v ← IO.ofExcept (view src)
  let .placed image _ ← IO.ofExcept (prepareInsertion src text 15 false none 4096 false true none false false true) |
    throw (IO.userError "source never places")
  let #[move] := image.moves | throw (IO.userError "multiple moves")
  let f := v.format
  let old ← IO.ofExcept (v.section src ".symtab")
  let symbols := (Array.range (old.file.len/f.symbol.size)).filter (fun i =>
    let field_ := f.field src f.symbol (old.file.pos+i*f.symbol.size)
    field_ .link == move.index && field_ .info%16==3)
  let #[owner] := symbols | throw (IO.userError "multiple static section owners")
  let word := fun (e : PlacementWrite) => match e with
    | .word s base k x => let span := s.locate k base; (span.pos,span.len,x)
    | .copy source dest n => (source,dest,n)
  let fields := image.operations.writes
  let actual ← IO.ofExcept (setClassPath src text true none 4096 false)
  for k in [0:fields.size+1] do
    let q := {image with operations := {image.operations with writes := (if k<fields.size then fields.eraseIdx! k else fields)}}
    let out ← IO.ofExcept q.emit
    let label := (fields[k]?.map word).map reprStr |>.getD "complete"
    let status := match observations src out text with
      | .error why => why
      | .ok vals => toString ((vals.filter (fun (x : String × Bool) => !x.2)).map Prod.fst)
    let sectionOwner := (do
      let w ← view out
      let syms ← w.section out ".symtab"
      let pool ← w.section out ".dynstr"
      let i ← uniqueIndex w.sections (· == pool) "section index"
      let get := f.field out f.symbol (syms.file.pos+owner*f.symbol.size)
      need (get .link == i && get .value == pool.addr && pool.addr==move.addr) "stale static section"
      return () : Except String Unit)
    IO.println s!"{k} {label} equalPublic={actual == out} failed={status} staticOwner={sectionOwner.isOk}"
