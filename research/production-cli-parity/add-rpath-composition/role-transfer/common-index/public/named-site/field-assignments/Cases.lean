import Reduced
open Patchelf Elf CLI ClassView MappedPathSet StoredNeeded FieldAssignments
def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    let e := (← IO.ofExcept ((parse src).mapError reprStr)).elf
    let arg := "x".toUTF8
    let a : FlagArgs := {values := [("--add-rpath",.inr arg)],files := #[file]}
    let some (.perRole s _ named) := addPathRequest? a src e | throw <| IO.userError "no per-role source"
    let p ← IO.ofExcept (prepare src s 29)
    let some site := namedAppendIndex? e s.view.format | throw <| IO.userError "no named site"
    let p := {p with sites := p.sites.push site}
    let roles := s.linked.toList ++ s.worlds.flatMap Prod.snd
    let goals := (roles.map fun r => appendPathComponent
      ((ShrinkPath.occurrences r.strings Prod.fst Prod.snd).1.join.getD {}) arg).toArray.push named
    let some picked ← IO.ofExcept (PathIndex.prepare p.sites arg (fun _ => true) goals p.sites.toList)
      | throw <| IO.userError "no picked indices"
    let ws := PathIndex.words p.format picked ++ p.fixed
    let (edits,keep) := split src ws p.reads
    let dense := storedRoleAppend a {} src e s arg named
    let small := ordinary a {} src e s arg named
    let equality := match dense,small with
      | .ok x,.ok y => x==y
      | .error x,.error y => x==y
      | _,_ => false
    unless equality do throw <| IO.userError "different producer"
    IO.println s!"{file}: {ws.length} demands / {p.reads.length} reads → {edits.length} writes / {keep.length} retained spans; writes={repr (edits.map (fun (s,b) => (s.pos,s.len,b.data.toList)))}; actual={repr (small.map ByteArray.size)}"
    if let .ok data := small then IO.FS.writeBinFile (file++".sparse") data
    if file.endsWith "common" then
      let some (w,_) := edits.head? | throw <| IO.userError "no changed word"
      let keepOne : Span := ⟨w.pos,1⟩
      let required := (keepOne,keepOne.bytes src)::ws
      let (e2,r2) := split src required p.reads
      let full := decide (Licensed src required p.reads)
      let reduced := decide (Licensed src e2 r2)
      let omitted := decide (Licensed src e2 p.reads)
      unless !full && !reduced && omitted do throw <| IO.userError "missing fixed conflict"
      let fixed := {p with fixed := (keepOne,keepOne.bytes src)::p.fixed}
      for result in [storedFromPlan src arg fixed goals,fromPlan src arg fixed goals] do
        match result with
        | .error "incompatible shared path-index bytes" => pure ()
        | _ => throw <| IO.userError "changed fixed-word diagnostic"
      IO.println s!"add original byte at {w.pos}: full={full}, reduced={reduced}, erase-before-reading={omitted}"
