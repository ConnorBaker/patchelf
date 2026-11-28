import ElfTheory.ExtendedLoad
import Editor.Interpreter
import HeaderRoles
open Editor Header HeaderRoles ElfTheory

def attempt (file name dest : String) : IO Unit := do
  let src ← IO.FS.readBinFile file
  let b := name.toUTF8
  let cases := [false,true].map fun rep => (prepare src (some b) none rep).bind (·.choose src)
  IO.println s!"{cases.map Option.isSome}"
  if let some out := edit src (some b) none then
    let (p,_) ← IO.ofExcept (readDirectory out)
    let some row := p.2.find? (·.kind == 3) | throw (IO.userError "missing interpreter")
    let named ← IO.ofExcept (Section.namedEntry out ".interp".toUTF8)
    unless (Interpreter.named out).toOption == some b && (Interpreter.runtime out).toOption == some b &&
      (wireAt out p.2 row.va).any (·.2 == b) && named.file.bytes out == b.push 0 do
      throw (IO.userError "fresh reader disagreement")
    IO.FS.writeBinFile dest out

def extent (file changed : String) : IO Unit := do
  let src ← IO.FS.readBinFile file
  let out ← IO.FS.readBinFile changed
  let (p,_) ← IO.ofExcept (readDirectory src)
  let (p',_) ← IO.ofExcept (readDirectory out)
  let some ip := p'.2.find? (·.kind == 3) | throw (IO.userError "missing interpreter")
  let some idx := p.2.findIdx? (fun l => l.kind == 1 && l.file.stop ≤ ip.file.pos && ip.file.pos ≤ l.file.stop+1)
    | throw (IO.userError "requires the original LOAD end or its one-byte neighbor")
  let some load := p.2[idx]? | throw (IO.userError "missing original LOAD")
  for pos in [load.file.stop,load.file.stop+1] do
    let some s := ExtendedLoad.offer? src p.2 idx pos ip.file.len | throw (IO.userError "missing extension")
    let paid := preserves src [⟨load.file.stop,1⟩] [(pos,ip.file.bytes out)]
    let exact := s.writes.all (fun (i,b) => out.extract i (i+b.size) == b)
    unless (pos == ip.file.pos) == exact && (load.file.stop < pos) == paid do
      throw (IO.userError "unexpected original byte or LOAD fields")
    IO.println s!"pos={pos} va={s.va} width={ip.file.len} paid={paid} LOAD fields={exact} EOF search={ExtendedLoad.start? src p.2 idx 1 ip.file.len}"

def main (args : List String) : IO Unit :=
  match args with
  | [src,path,dest] => attempt src path dest
  | [src,changed] => extent src changed
  | _ => throw (IO.userError "original path destination | original resized-by-broader")
