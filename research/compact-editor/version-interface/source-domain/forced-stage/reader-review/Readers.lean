import WheelFile
open Editor Header Dynamic FileReading
open private geometryQuery Image Image.strtab Image.references Reference Reference.name Reference.toOperand Operand Operand.role image from Editor.Dynamic
def wheelReadAudit (parent : String) (interleaved : Bool) : IO Unit := do
  let args := ["default-fresh","default-resident","single-fresh","single-resident"].flatMap fun x =>
    [parent++"/"++x,parent++"/"++x++"-swap"]
  for d in args do
    let src ← IO.FS.readBinFile (d++"/original.so")
    let [_,old,new,_,_,path,file,""] := (← IO.FS.readFile (d++"/args")).splitOn "\n" | throw (IO.userError "args")
    let some ⟨w1,_,_⟩ := Wheel.first src file old new path | throw (IO.userError "first")
    let mid := emit src w1
    unless mid == (← IO.FS.readBinFile (d++"/mid.so")) do throw (IO.userError "not ordinary forced SET")
    let original ← IO.ofExcept (image src)
    let refs ← IO.ofExcept (Image.references original src)
    let wants := setSearchPath true path.toUTF8
    let changed := refs.filter fun r => let reading := (Operand.role (Reference.toOperand r),Reference.name r)
                                        wants reading != reading
    let some ⟨w2,_⟩ := Wheel.second mid old.toUTF8 new.toUTF8 | throw (IO.userError "second")
    let out := emit mid w2
    unless out == (← IO.FS.readBinFile (d++"/moved/relocprobe/engine.so")) do throw (IO.userError "not public file")
    let ⟨(ph,ps),(sh,ss)⟩ ← IO.ofExcept (readDirectory out)
    let spans := (geometryQuery ((ph,ps),(sh,ss))).run.spans out
    let v ← IO.ofExcept (image out)
    let shstr ← IO.ofExcept (Section.stringTable (out.extract 0 64) ss)
    let scope ← IO.ofExcept (namedScope out)
    let dtab ← IO.ofExcept (namedIn scope ".dynamic")
    let str ← IO.ofExcept (namedIn scope ".dynstr")
    let named := (Wheel.retainedPath mid w2 path.toUTF8).isSome
    let pub := (Wheel.construct src file old new path).isSome
    let expected := !d.endsWith "-swap" || interleaved
    unless named == expected && pub == expected do throw (IO.userError s!"unexpected eligibility {d}: {named} {pub}")
    if d.endsWith "/default-fresh" then
      unless (Wheel.construct src file old new "@unavailable/path").isSome do throw (IO.userError "@file qualifier changed")
    IO.println s!"{d} size={out.size} compared={refs.length} changed={changed.length} stage1={w1.length} stage2={w2.length} named={named} publication={pub} phdr={ph.len} shdr={sh.len} geometry={spans.map fun a => (a.pos,a.len)} pool={(Image.strtab v).file.len} namedSHT+str+dyna+pool={[sh.len,shstr.file.len,dtab.file.len,str.file.len]}"
#eval show IO Unit from do wheelReadAudit (← IO.getEnv "WHEEL_ORDER_CASES").get! ((← IO.getEnv "WHEEL_INTERLEAVED") == some "1")
