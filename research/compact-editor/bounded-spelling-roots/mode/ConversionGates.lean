import ConversionBinding
open ElfTheory Editor.Header ElfTheory.Addition

def probes (src name : ByteArray) := Id.run do
  let some o := Removal.original? src | return "original refused"
  let some s := PathFitting.acquire? src o 15 name | return "no fitting source"
  let some held := Removal.protected? src o.root o.rows o.rows | return "original startup"
  let some spans := enrolled? o o.rows s.writes true false | return "original enrollment"
  let [va] := NeededRead.values (Removal.key o.rows) 5 | return "missing DT_STRTAB"
  let [len] := NeededRead.values (Removal.key o.rows) 10 | return "missing DT_STRSZ"
  let some sons := Removal.roleNames 14 o.tables o.rows | return "failed SONAME"
  let shape := decide (OriginalFitting.Geometry true o s spans va len sons)
  let word := wordFits src held o.root.f.width (Selection.runpath.word o 0) s.index
  let some i := input? src [name] .fitting .runpath | return s!"{shape} {word} input refused"
  let some original := i.protection? | return s!"{shape} {word} enrollment refused"
  let writes := i.stage ++ [(i.bound.root.named.file.pos,i.raw)]
  let combined := original.all (·.stop ≤ src.size) && preserves src original writes
  let some extra := i.bound.support? i.after i.raw | return s!"{shape} {word} {combined} support refused"
  return s!"{shape} {word} input {combined} {Removal.licensed i.bound i.raw extra} {(setPath? src name false).isSome}"

def exercise : IO Unit := do
  let some path ← IO.getEnv "ELF_CONVERSION_SOURCE" | throw (IO.userError "missing source")
  let some name ← IO.getEnv "ELF_CONVERSION_NAME" | throw (IO.userError "missing name")
  IO.println (probes (← IO.FS.readBinFile path) name.toUTF8)
#eval exercise
