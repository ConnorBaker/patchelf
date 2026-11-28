import ElfTheory.PairExtent
import ElfTheory.FirstPathPublication

open ElfTheory Editor Editor.Header ElfTheory.FirstPath

def main (args : List String) : IO Unit := do
  let [stock,declared,legacy] := args | throw (IO.userError "expected MIPSEL MIPSEL-WITH-OBJECT EARLIER-PAIRED")
  let path := "/foo:/bar:/xxxxxxxxxxxxxxx".toUTF8
  let name := "/lib/ld-linux-aarch64.so.1".toUTF8
  let fresh ← IO.FS.readBinFile legacy
  for (input,full) in [(stock,false),(declared,true)] do
    let src ← IO.FS.readBinFile input
    let some (o,pool) := FirstPath.original? src path | throw (IO.userError "missing source")
    let bytes := pool.file.bytes src
    let wire := name.push 0
    unless pool.file == ⟨936,133⟩ && pool.va == 0x4003a8 do throw (IO.userError "unexpected original pool")
    let starts := List.range (pool.file.len-name.size)
    let resident := starts.filter fun i => (Area.mk (pool.file.pos+i) wire.size).bytes src == wire
    unless resident.isEmpty do throw (IO.userError "resident full spelling")
    for (extra,label) in [([],"none"),([Area.mk pool.va 1],"first"),([Area.mk pool.va pool.file.len],"all")] do
      let selected := ElfPairExtent.edit? src path name extra
      let atIndex := selected.bind fun out =>
        ((Section.site out ".interp".toUTF8).toOption.map (fun s => s.entry.file.pos-pool.file.pos))
      IO.println s!"{input} extra={label} starts={starts.length}, winner={atIndex}, output={selected.map ByteArray.size}"
      if full || label == "all" then
        unless selected.isNone do throw (IO.userError "unexpected write into held pool")
      else
        let some out := selected | throw (IO.userError "missing original-subscription winner")
        let expected := if label == "first" then 1 else 0
        unless atIndex == some expected && ElfPairExtent.reads out name do throw (IO.userError "wrong original-coordinate winner")
        unless (FirstPath.original? out path).isNone do throw (IO.userError "already installed path accepted as absent")
        unless (ElfPairExtent.edit? out path name).isNone do throw (IO.userError "already installed compound replay")
    if full then
      let licensed := starts.all fun i =>
        let window := [Area.mk (pool.file.pos+i) wire.size]
        (FirstPathO32.protect? src o.root o.rows o.root.programs window).any (·.contains pool.file)
      unless licensed do throw (IO.userError "some destination omits the original full object")
      let some winner := FirstPath.choose? src path | throw (IO.userError "path singleton failed")
      IO.println s!"singleton permission={winner.permitted}, enrolled={winner.held.contains pool.file}, singleton old-pool bytes={pool.file.bytes winner.output == bytes}, earlier bytes={pool.file.bytes fresh == bytes}, earlier interpreter={ElfPairExtent.reads fresh name}"
      unless winner.permitted && pool.file.bytes winner.output == bytes &&
        pool.file.bytes fresh == bytes && ElfPairExtent.reads fresh name do throw (IO.userError "earlier represented resource")
