import Editor.Dynamic
import ELFSage.Types.ProgramHeaderTable
import ELFSage.Types.SectionHeaderTable
import ELFSage.Types.Dynamic
open Editor Header ProgramHeaderTableEntry SectionHeaderTableEntry

def sageRow (f : Format) (fileSize : Nat) (program : Bool) (base : Nat) (b : ByteArray) (start : Nat) :
    Except String Entry := do
  let e : Entry ← if program then do
    let p ← (mkRawProgramHeaderTableEntry? b f.wide f.big start).mapError fun _ => "truncated ELF field"
    pure ⟨base,p_type p,⟨p_offset p,p_filesz p⟩,p_vaddr p,p_memsz p,p_flags p,p_align p,0⟩
  else do
    let s ← (mkRawSectionHeaderTableEntry? b f.wide f.big start).mapError fun _ => "truncated ELF field"
    pure ⟨base,sh_type s,⟨sh_offset s,sh_size s⟩,sh_addr s,sh_size s,sh_link s,sh_addralign s,sh_name s⟩
  unless (!program && e.kind == 8) || e.file.stop ≤ fileSize do throw "ELF extent exceeds file"
  return e

def fields (p : Entry) := [p.base,p.kind,p.file.pos,p.file.len,p.va,p.extent,p.info,p.alignment,p.nameIndex]
def errText {α} : Except String α → String | .ok _ => "ok" | .error s => s
def key : Except String Entry → String | .ok p => toString (fields p) | .error s => s

def arrayEntries (f : Format) (fileSize : Nat) (program : Bool) (t : TableSpec) (b : ByteArray) :
    Except String (Area × Array Entry) := do
  let rows ← Array.ofFnM (n := t.count) fun i => readEntry f fileSize program
    (t.pos+i.val*t.stride) b (i.val*t.stride)
  return (⟨t.pos,t.stride*t.count⟩,rows)

def main (argv : List String) : IO Unit := do
  for file in argv do
    let b ← IO.FS.readBinFile file
    let f := format b
    let head := b.extract 0 f.headerSize
    IO.println s!"{file}: {head.size}B header {errText (check head)} {errText (mkRawELFHeader? head)}"
    let falseMagic := head.data.set! 0 0
    IO.println s!"bad magic {errText (check ⟨falseMagic⟩)} / {errText (mkRawELFHeader? ⟨falseMagic⟩)}"
    for prog in [true,false] do
      let t ← IO.ofExcept (tableSpec head prog)
      for i in [:t.count] do
        let off := t.pos+i*t.stride
        let orig := readEntry f b.size prog off b off
        let sage := sageRow f b.size prog off b off
        unless key orig == key sage do throw (IO.userError s!"{prog}:{i}: {key orig} / {key sage}")
      let window := b.extract t.pos (t.pos+t.stride*t.count)
      let actual ← IO.ofExcept (entries f b.size prog t window)
      let alternative ← IO.ofExcept (arrayEntries f b.size prog t window)
      unless actual.2.map fields == alternative.2.map fields do throw (IO.userError "array domain")
      IO.println s!"{prog} rows {t.count} identical"
      unless prog do
        let shortRow := b.extract t.pos (t.pos+t.stride-f.width)
        IO.println s!"shortRow actual SHT {key (readEntry f b.size false t.pos shortRow)} / {key (sageRow f b.size false t.pos shortRow 0)}"
        for kind in [3,8] do
          let row := emit (b.extract t.pos (t.pos+t.stride)) [
            (4,f.encode kind 4),(f.rowOffset false,f.encode b.size f.width),(f.rowSize false,f.encode 1 f.width)]
          let first := errText (readEntry f b.size false t.pos row)
          let second := errText (sageRow f b.size false t.pos row 0)
          unless first == second && first == (if kind == 8 then "ok" else "ELF extent exceeds file") do
            throw (IO.userError s!"section file bounds: {first} / {second}")
    let (fmt,dyn,_) ← IO.ofExcept (Dynamic.neededInput b)
    let mut failures := #[]
    for i in [:dyn.size / (2*fmt.width)] do
      let (tag,_) ← IO.ofExcept (Dynamic.cellAt fmt dyn i)
      if tag == 0 then break
      if let .error e := mkRawDynamicEntry? dyn fmt.wide fmt.big (i*2*fmt.width) then
        failures := failures.push (tag,e)
    IO.println s!"ELFSage unsupported {failures.toList}"
    let names ← IO.ofExcept (Dynamic.neededLines b)
    IO.println s!"NEEDED {names.map (fun x => String.fromUTF8! (x.toOption.get!))}"
