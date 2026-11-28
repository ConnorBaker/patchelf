import ElfTheory.RelocationTargets
import ElfTheory.Removal
import Legacy

open ElfTheory Editor.Header

/-- Legacy is the original module from 6d3b79a8a, with only its namespace renamed.
    The adaptive queries agree before the choice of bytes, including errors and read order. -/
theorem old_relocation_query (n m : Nat) (ps : Array Entry) (rs : List (Nat × Nat)) (d : Entry)
    (abi : m = 62 ∨ m = 183) :
    RelocationTargets.reading n ⟨true,false⟩ m ps rs d = Legacy.reading n ⟨true,false⟩ m ps rs d := by
  rcases abi with rfl | rfl <;> rfl

private def check (name : String) (now boundedCode : Bool) : IO Unit := do
  let src ← IO.FS.readBinFile name
  let some o := Removal.original? src true | throw <| IO.userError name
  let g := o.root
  let rows := (if now then [(24,0)] else []) ++ o.rows
  -- The DYNAMIC rows and program roots have already been independently elected.
  -- Withdrawing only the section directory isolates the loader-side dependency.
  let cut := Editor.Header.emit src [(32,g.f.encode 0 4),(48,g.f.encode 0 2)]
  let q := (RelocationTargets.reading src.size g.f g.machine g.programs rows g.runtime).run
  let blank := q.run cut
  unless blank.isOk == (now || !boundedCode) do throw <| IO.userError "wrong section dependency"
  let header := Area.mk 0 52
  let hits := (q.spans src).countP (· == header)
  unless (if now || !boundedCode then hits == 0 else hits == 3) do throw <| IO.userError s!"header reads {hits}"
  -- A zero-length PLT demands no executable section, even if lazy binding is possible.
  let empty := o.rows.map fun (k,v) => (k, if k == 2 then 0 else v)
  let absent := (RelocationTargets.reading src.size g.f g.machine g.programs empty g.runtime).run
  unless (absent.run cut).isOk && !(absent.spans cut).contains header do
    throw <| IO.userError "empty PLT imported the section directory"
  IO.println s!"forced eager {now}, sectionless {blank.isOk}, directory acquisitions {hits}"

def main (args : List String) : IO Unit := do
  let (stock,boundedCode) ← match args with
    | [stock] => pure (stock,true)
    | [stock,"pointer"] => pure (stock,false)
    | _ => throw <| IO.userError "pass the original no-rpath-i386 fixture, optionally followed by pointer"
  check stock false boundedCode
  check stock true boundedCode
