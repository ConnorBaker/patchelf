import ElfTheory.FirstPathPublication
open ElfTheory

private def source? (src path : ByteArray) := do
  let (o,pool) ← FirstPath.original? src path
  let size := pool.file.len+path.size+1
  let pos ← FirstPath.position? o pool size 2 [] false
  let loc ← ExtendedLoad.offer? src o.root.programs 2 pos size
  let p ← FirstPath.bind? src path o pool loc []
  guard (p.permitted && p.certificate?.isSome)
  return p

def main (args : List String) : IO Unit := do
  let path := ("/foo:/bar:/" ++ String.ofList (List.replicate 4324 'x')).toUTF8
  for arg in args do
    let src ← IO.FS.readBinFile arg
    let expected ← IO.FS.readBinFile ⟨arg++"-selected"⟩
    let some p := source? src path | throw (IO.userError "original source qualification refused")
    unless FirstPath.set? src path == some expected && p.output == expected do
      throw (IO.userError "different public bytes")
    IO.println (repr (arg,p.registered.val.map fun ((_,q),name,_) => (q,name)))
  let cell (b : UInt8) := fun i => if i == 0 then some b else none
  let a := InitialWire.virtual (cell 90) 2
  let b := InitialWire.virtual (cell 71) 2
  let c := InitialWire.virtual (fun i => if i == 0 then some 90 else some 0) 2
  let read := InitialWire.pathname 2 0 []
  unless (read.run a).isNone && (read.run b).isNone && read.run c == some [90] &&
    !InitialWire.licensed b (InitialWire.receipt read a).2 && !InitialWire.licensed c (InitialWire.receipt read a).2 do
    throw (IO.userError "fault boundary or earlier prefix changed")
