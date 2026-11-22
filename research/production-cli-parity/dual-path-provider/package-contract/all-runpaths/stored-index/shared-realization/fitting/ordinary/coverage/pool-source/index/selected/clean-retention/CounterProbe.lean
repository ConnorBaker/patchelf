import CleanObject
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded Moved
def Moved.fieldObject (src : ByteArray) : IO Unit := do
  let raw := "$ORIGIN/../lib".toUTF8
  let r ← IO.ofExcept (qualify src raw)
  let old ← IO.ofExcept (initialObjects src)
  for (n,b) in [("raw",r.middle),("clean",r.clean)] do
    let some t ← IO.ofExcept (pathNameSource b) | throw (IO.userError "missing roles")
    let p := b.extract 1045256 1045264
    IO.println s!"{n} d_val bytes {p.data}; {n} path requested {normalize t.meaning == setMeaning r.before.meaning raw true}; policy {policies t==policies r.before}; reloc {repr (retainRuntimeRelocations src b)}; objects {old == (← IO.ofExcept (initialObjects b))}; checked {repr ((checkElected src r.before t raw true b).map ByteArray.size)}"

  let some t ← IO.ofExcept (pathNameSource r.clean) | throw (IO.userError "missing target")
  let (_,a) :: _ := r.before.worlds | throw (IO.userError "no worlds")
  let (_,b) :: _ := t.worlds | throw (IO.userError "no fresh worlds")
  let x :: _ := a | throw (IO.userError "no roles")
  let y :: _ := b | throw (IO.userError "no fresh roles")
  let pick := fun (os : List ObjectLocation) => os.find? fun o => o.table==24 && o.symbol==4
  let some sx := pick (← IO.ofExcept (pathObjects src r.before)) | throw (IO.userError "no source object")
  let some sy := pick (← IO.ofExcept (pathObjects r.clean t)) | throw (IO.userError "no target object")
  let check := (Moved.Objects.payload r r.before.view t.view x.layers y.layers sx.memory sy.memory).map (fun _ => ())
  let pe ← IO.ofExcept ((parse src).mapError (fun e => (ValidateFailure.parseFailed e).message))
  IO.println s!"source d_val bytes {(src.extract 1045256 1045264).data}; independent object resource {repr check}; actual ordinary mover {repr ((CLI.moveOrdinaryPool src pe.elf raw).map ByteArray.size)}"
