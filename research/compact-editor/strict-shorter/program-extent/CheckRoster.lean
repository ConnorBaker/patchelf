import ElfTheory.Removal
open ElfTheory Editor.Header

/-- Run on upstream's no-rpath-i386; only r_info of the first REL changes. -/
def main (args : List String) : IO Unit := do
  let [input] := args | throw (IO.userError "expected upstream no-rpath-i386")
  let source ← IO.FS.readBinFile input
  let f := format source
  for (info,roster,started) in [(3*256+6,true,true),(3*256+99,true,false),(255*256,false,true)] do
    let b := emit source [(668,f.encode info 4)]
    let some o := Removal.original? b true | throw (IO.userError "original DYNAMIC")
    let g := o.root
    let objects := (PoolUses.objectsFor [g.named.file] b.size g.programs g.sections f o.rows).run
    let startup := (RelocationTargets.reading b.size f g.machine g.programs o.rows g.runtime g.sections).run
    let ran := fun {α : Type} (q : Acquisition.Query (Except String α)) => (q.run b).toOption.isSome
    unless ran objects == roster && ran startup == started &&
        (objects.spans b).contains ⟨669,3⟩ && !(objects.spans b).contains ⟨668,4⟩ &&
        (startup.spans b).contains ⟨668,4⟩ do
      throw (IO.userError s!"unexpected r_info observation for {info}")
    unless (Removal.subscribers? b g o.rows [g.named.file]).isSome == (roster && started) do
      throw (IO.userError s!"combined original reader for {info}")
  IO.println "The roster reads the ordinal. Startup also reads the type. Both enter source qualification."
