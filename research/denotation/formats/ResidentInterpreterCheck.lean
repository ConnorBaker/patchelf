import HeaderRolesSource
import Editor.Interpreter

open Editor Header HeaderRoles ElfTheory

/-- Reuse the existing offer at the source's named occurrence, with a supplied
    Linux extent. This compares representations of an allocated PROGBITS row. -/
def namedTask (src name : ByteArray) (width : Nat) : Option (Task × Nat × Nat) := do
  let (prog,sect) ← (readDirectory src).toOption
  let [p] := prog.2.toList.filter (·.kind == 3) | none
  let q ← (Section.namedEntry src ".interp".toUTF8).toOption
  let idx ← sect.2.findIdx? (·.base == q.base)
  let f := format src
  let kernel : Area := ⟨q.file.pos,width⟩
  let (wire,last) ← Interpreter.wire? (width-1) name.data.toList
  guard (q.kind == 1 && wire.length ≤ q.file.len && kernel.stop ≤ src.size && q.file.pos % max 1 p.alignment == q.va % max 1 p.alignment)
  let program := [f.putWord p.base (f.rowOffset true) kernel.pos,f.putWord p.base (f.rowSize true) width]
  let (sizes,symbols) ← (Dynamic.sectionBinding src sect.2 q idx q.file.pos q.va wire.length).toOption
  guard (symbols.all fun (i,b) => src.extract i (i+b.size) == b)
  let names := [(kernel.pos,wire.toByteArray),(kernel.stop-1,⟨#[last]⟩)]
  let held := ⟨0,f.headerSize⟩ :: (sect.2.toList.filter (fun s => s.kind != 8 && s.base != q.base)).map (·.file) ++
    (prog.2.toList.filter (fun r => r.kind != 1 && r.base != p.base && !(r.kind == 6 && r.file == prog.1))).map (·.file)
  let cells := ((f.putWord p.base (f.rowAddress true) q.va)::program ++ sizes ++ names ++ symbols).map fun (i,b) => Area.mk i b.size
  let objects ← ((PoolUses.objectsFor cells src.size prog.2 sect.2 f []).run.run src).toOption
  let notes ← ((ResolutionNote.carrierAreas src.size).run.run src).toOption
  return (⟨program,held,some ({p with file := kernel},name,q.file.pos),prog.2,names,prog.1,sect.1,sizes,symbols,
    notes ++ objects.flatMap (fun (_,xs) => xs.map Prod.fst)⟩,kernel.pos,q.va)

def answers (src name : ByteArray) (width : Nat) : Option ByteArray := do
  let (t,pos,va) ← namedTask src name width
  return emit src (← t.offer src pos va)

def check (src : ByteArray) (expected : List Bool) : IO Unit := do
  let name := "ld-linux-x86-64.so.2".toUTF8
  let (prog,_) ← IO.ofExcept (readDirectory src)
  let some p := prog.2.find? (·.kind == 3) | throw (IO.userError "missing program")
  let q ← IO.ofExcept (Section.namedEntry src ".interp".toUTF8)
  let notes ← IO.ofExcept ((ResolutionNote.carrierAreas src.size).run.run src)
  unless !(notes.isEmpty) && (notes.any (·.pos == 560)) do throw (IO.userError "wrong note fixture")
  let widths := [name.size+1,q.file.len,p.file.len]
  let outputs := widths.map (answers src name)
  IO.println s!"{widths}, offered {outputs.map Option.isSome}"
  unless outputs.map Option.isSome == expected do throw (IO.userError "unexpected feasibility")
  for out in outputs.reduceOption do
    let (ps,_) ← IO.ofExcept (readDirectory out)
    let some ph := ps.2.find? (·.kind == 3) | throw (IO.userError "lost program")
    let fresh ← IO.ofExcept (Section.namedEntry out ".interp".toUTF8)
    let newNotes ← IO.ofExcept ((ResolutionNote.carrierAreas out.size).run.run out)
    unless fresh.file.bytes out == name.push 0 && (Editor.Interpreter.named out).toOption == some name &&
      (Editor.Interpreter.runtime out).toOption == some name && (wireAt out ps.2 ph.va).any (·.2 == name) &&
      newNotes == notes && notes.all (fun a => a.bytes out == a.bytes src) do
      throw (IO.userError "changed reading")

/-- In the upstream linker fixture the empty PT_DYNAMIC can act as an independent
    opaque program reading the original size word. The PT_NOTE remains in place. -/
def watchSize (src : ByteArray) (n : Nat) : Option ByteArray := do
  let (ps,_) ← (readDirectory src).toOption
  let [p] := ps.2.toList.filter (·.kind == 3) | none
  let [r] := ps.2.toList.filter (fun r => r.kind == 2 && r.file.len == 0) | none
  let f := format src
  let field := p.base+f.rowSize true
  return emit src <| [(r.base,f.encode 0x6f123456 4),(r.base+f.pick 24 4,f.encode 4 4),
    f.putWord p.base (f.rowSize true) n,f.putWord p.base f.memorySize n,
    f.putWord r.base (f.rowOffset true) field,f.putWord r.base (f.rowAddress true) field,
    f.putWord r.base f.physical field,f.putWord r.base (f.rowSize true) f.width,
    f.putWord r.base f.memorySize f.width]

def main (args : List String) : IO Unit := do
  if let [file,path] := args then
    let src ← IO.FS.readBinFile file
    let (ps,_) ← IO.ofExcept (readDirectory src)
    let some ph := ps.2.find? (·.kind == 3) | throw (IO.userError "no program")
    let name := path.toUTF8
    let vals := [name.size+1,ph.file.len].map (fun n => (answers src name n).isSome)
    let already := (HeaderRoles.edit src (some name) none).isSome
    IO.println s!"prior {already}, common exact and original extent {vals}"
    return
  let [plain] := args | throw (IO.userError "upstream contiguous-note-sections | source requested-name")
  let src ← IO.FS.readBinFile plain
  check src [true,true,true]
  for (width,hasAnswer) in [(63,true),(65,false)] do
    let some held := watchSize src width | throw (IO.userError "missing independent field reader")
    check held [false,false,hasAnswer]
